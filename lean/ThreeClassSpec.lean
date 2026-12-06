import Spec

/-! The three-class subsystem retains precisely aŚ, jhaL and yaY.
The other two rows in the earlier companion impose no requirement here. -/
set_option autoImplicit false
namespace Panini.Project3.ThreeClass

inductive Row where | aSh | jhaL | yaY
  deriving DecidableEq

def five : Row → Five
  | .aSh => .aSh | .jhaL => .jhaL | .yaY => .yaY

def Word (sz : Band → Nat) (w : List (Letter sz)) : Prop :=
  CompleteWord w ∧ ∀ r : Row, Realizes w (fun x => x.1 ∈ bands (five r))

def Actual (m : Matrix) (w : List Sound) : Prop :=
  CompleteWord w ∧ ∀ r : Row, Realizes w (m (fiveKey (five r)))

/-- Heterogeneous copy ceilings, for six nonempty bands and a singleton hub. -/
def CapacityClaim : Prop :=
  ∀ sz : Band → Nat, (∀ g, 0 < sz g) → sz .hub = 1 →
  ∀ cap : Letter sz → Nat, (∃ w, Word sz w ∧ ∀ x, w.count x ≤ cap x) ↔
    AtLeastOneMore cap [.hub] ∨ AtLeastOneMore cap [.voiced,.semiNasal] ∨
    AtLeastOneMore cap [.voiced,.voiceless]

/-- Every feasible three-row word can be rearranged to satisfy all five rows
with exactly the same copies of every letter. -/
def RearrangementClaim : Prop :=
  ∀ sz : Band → Nat, (∀ g, 0 < sz g) → sz .hub = 1 →
    ∀ w : List (Letter sz), Word sz w → ∃ u, FiveWord sz u ∧ w.Perm u

def LengthClaim : Prop :=
  ∀ sz : Band → Nat, (∀ g, 0 < sz g) → sz .hub = 1 →
    MinimumLength (Word sz) (baseSize sz + 1) ∧
    MinimumLength (fun w => Word sz w ∧ OneHub w)
      (baseSize sz + sz .voiced + min (sz .semiNasal) (sz .voiceless))

def SanskritClaim (m : Matrix) : Prop :=
  MinimumLength (Actual m) 43 ∧
  MinimumLength (fun w => Actual m w ∧ hOccurrences w = 1) 61

end Panini.Project3.ThreeClass
