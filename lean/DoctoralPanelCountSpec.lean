import DoctoralPanelSpec

/-! Two published Bhagavadgītā aggregate strata (Patel 2018, ch. 7).
The 55 pūrvarūpa tokens share e + short a. Table 7.6 reports six, one and one
visible cases with left au before a, i and u. The neighboring glide-deletion
stratum has a different observation policy and is excluded. -/
set_option autoImplicit false
namespace Panini.Project3.DoctoralPanel.Counts
open Edition

inductive Bin where | priorEA | auA | auI | auU deriving DecidableEq

def multiplicity : Bin → Nat
  | .priorEA => 55 | .auA => 6 | .auI => 1 | .auU => 1

def boundary : Bin → Window
  | .priorEA => afterWord .e (.base .a)
  | .auA => afterWord .au (.base .a)
  | .auI => afterWord .au (.base .i)
  | .auU => afterWord .au (.base .u)

def visible : Bin → List Phone
  | .priorEA => [.s .e]
  | .auA => [.longA,.s .v,.s .a]
  | .auI => [.longA,.s .v,.s .i]
  | .auU => [.longA,.s .v,.s .u]

def Observes (m : Matrix) (f : Slot → Slot) : Prop :=
  ∀ b : Bin, ∀ _ : Fin (multiplicity b),
    ∃ a, Applies m f (boundary b) a ∧ emit (boundary b) a = visible b

structure Table where
  e : Slot
  o : Slot
  ai : Slot
  au : Slot
deriving DecidableEq

def assign (t : Table) : Slot → Slot
  | .e => t.e | .o => t.o | .ai => t.ai | .au => t.au

def encode (f : Slot → Slot) : Table := ⟨f .e, f .o, f .ai, f .au⟩

def slots : List Slot := [.e,.o,.ai,.au]

def allTables : List Table :=
  slots.flatMap fun a => slots.flatMap fun b => slots.flatMap fun c =>
    slots.map fun d => ⟨a,b,c,d⟩

def valid (t : Table) : Bool := decide
  (t.e ≠ t.o ∧ t.e ≠ t.ai ∧ t.e ≠ t.au ∧ t.o ≠ t.ai ∧ t.o ≠ t.au ∧ t.ai ≠ t.au)

def permutations : List Table := allTables.filter valid

def compatible : List Table := permutations.filter (fun t => t.au == .au)

def PatelClaim : Prop :=
  multiplicity .priorEA + multiplicity .auA + multiplicity .auI + multiplicity .auU = 63 ∧
  (∀ f, assign (encode f) = f) ∧ permutations.Nodup ∧ permutations.length = 24 ∧
  compatible.Nodup ∧ compatible.length = 6 ∧
  (∀ m, (m = editorial ∨ m = printed) → ∀ f, (Observes m f ↔ f .au = .au) ∧
    (encode f ∈ permutations ↔ OneToOne f) ∧
    (encode f ∈ compatible ↔ OneToOne f ∧ Observes m f))

end Panini.Project3.DoctoralPanel.Counts
