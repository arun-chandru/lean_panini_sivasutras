import Rule8237Spec

/-! Prospectively registered panel for A.6.1.78 and A.6.1.109. Each window
starts after lexical, suffix and grade selection, with ordinary (non-pluta,
non-pragṛhya) segments. The two named rules produce one local trace. -/
set_option autoImplicit false
namespace Panini.Project3.DoctoralPanel
open Edition

inductive Slot where | e | o | ai | au deriving DecidableEq
def fromSlot : Slot → Sound | .e => .e | .o => .o | .ai => .ai | .au => .au
def slot? : Sound → Option Slot
  | .e => some .e | .o => some .o | .ai => some .ai | .au => some .au | _ => none

/-- Each replacement is a two-segment string. The new distinction ā/a
is absent from the original 42 base-sound types and is kept explicitly. -/
inductive Phone where | s (sound : Sound) | longA | visarga
def outputPair : Slot → List Phone
  | .e => [.s .a, .s .y] | .o => [.s .a, .s .v]
  | .ai => [.longA, .s .y] | .au => [.longA, .s .v]

inductive Right where | base (sound : Sound) | longA
def rightBase : Right → Sound | .base s => s | .longA => .a
def rightPhone : Right → Phone | .base s => .s s | .longA => .longA

structure Window where
  left : Sound
  right : Right
  wordFinal : Bool
  continuous : Bool

inductive Action where | ordered (replacement : Slot) | prior | outside deriving DecidableEq

def General (m : Matrix) (w : Window) : Prop :=
  w.continuous = true ∧ m .eC w.left ∧ m .aC (rightBase w.right)
def Special (m : Matrix) (w : Window) : Prop :=
  w.continuous = true ∧ w.wordFinal = true ∧ m .eNg w.left ∧ w.right = .base .a

/-- The commentator calls the second provision an exception. An order assigns
each source position one of the four replacement strings. -/
def Applies (m : Matrix) (order : Slot → Slot) (w : Window) : Action → Prop
  | .prior => Special m w
  | .ordered j => ¬ Special m w ∧ General m w ∧ ∃ i, slot? w.left = some i ∧ order i = j
  | .outside => ¬ Special m w ∧ ¬ General m w

def ordinaryEc (s : Sound) : Bool := (slot? s).isSome
def ordinaryEng : Sound → Bool | .e | .o => true | _ => false
def isShortA : Right → Bool | .base .a => true | _ => false
def vowelB (s : Sound) : Bool := match bandOf s with | .vowel => true | _ => false

def ordinary? (w : Window) : Bool :=
  w.continuous && ordinaryEc w.left && vowelB (rightBase w.right)
def exception? (w : Window) : Bool :=
  w.continuous && w.wordFinal && ordinaryEng w.left && isShortA w.right

def predicted (order : Slot → Slot) (w : Window) : Action :=
  if exception? w then .prior else
    if ordinary? w then (slot? w.left).elim .outside (fun i => .ordered (order i))
    else .outside

def emit (w : Window) : Action → List Phone
  | .prior => [.s w.left]
  | .ordered j => outputPair j ++ [rightPhone w.right]
  | .outside => [.s w.left, rightPhone w.right]

def Derives (m : Matrix) (order : Slot → Slot) (pre : List Phone)
    (w : Window) (tail surface : List Phone) : Prop :=
  ∃ a, Applies m order w a ∧ surface = pre ++ emit w a ++ tail

def insideA (i : Slot) : Window := ⟨fromSlot i, .base .a, false, true⟩
def pre : Slot → List Phone
  | .e | .ai => [.s .c] | .o | .au => [.s .l]
def post : Slot → List Phone
  | .e | .o => [.s .n, .s .a, .s .m]
  | .ai | .au => [.s .k, .s .a, .visarga]

/-- First four lexical examples in the pinned Kāśikā passage, in order. -/
def published : Slot → List Phone
  | .e => [.s .c, .s .a, .s .y, .s .a, .s .n, .s .a, .s .m]
  | .o => [.s .l, .s .a, .s .v, .s .a, .s .n, .s .a, .s .m]
  | .ai => [.s .c, .longA, .s .y, .s .a, .s .k, .s .a, .visarga]
  | .au => [.s .l, .longA, .s .v, .s .a, .s .k, .s .a, .visarga]

def afterWord (left : Sound) (right : Right) : Window := ⟨left,right,true,true⟩

def SourceOrderClaim : Prop :=
  (throughLine (reading .eC).endRow).drop ((reading .eC).startPos-1) =
    [fromSlot .e, fromSlot .o, fromSlot .ai, fromSlot .au] ∧
  (∀ m, (m = editorial ∨ m = printed) →
    ∀ s, (m .eC s ↔ ordinaryEc s = true) ∧ (m .eNg s ↔ ordinaryEng s = true) ∧
      (m .aC s ↔ vowelB s = true))

def ScheduleClaim (m : Matrix) : Prop :=
  (∀ order w a, Applies m order w a ↔ a = predicted order w) ∧
  (∀ w, General m w ∧ Special m w ↔ exception? w = true)

def CaseClaim (m : Matrix) : Prop :=
  (∀ i surface, Derives m id (pre i) (insideA i) (post i) surface ↔ surface = published i) ∧
  (∀ order i, Derives m order (pre i) (insideA i) (post i) (published i) ↔ order i = i) ∧
  (∀ order surface, Derives m order [.s .a,.s .g,.s .n] (afterWord .e (.base .a))
      [.s .t,.s .r,.s .a] surface ↔ surface = [.s .a,.s .g,.s .n,.s .e,.s .t,.s .r,.s .a]) ∧
  (∀ order surface, Derives m order [.s .v,.longA,.s .y] (afterWord .o (.base .a))
      [.s .t,.s .r,.s .a] surface ↔ surface = [.s .v,.longA,.s .y,.s .o,.s .t,.s .r,.s .a]) ∧
  (∀ order a, Applies m order (afterWord .o .longA) a ↔ a = .ordered (order .o)) ∧
  (∀ order a, Applies m order (afterWord .o (.base .t)) a ↔ a = .outside)

def LiteraryClaim (m : Matrix) : Prop :=
  (∀ order surface, Derives m order [.s .t] (afterWord .e (.base .a)) [.s .d,.s .y,.s .a] surface
      ↔ surface = [.s .t,.s .e,.s .d,.s .y,.s .a]) ∧
  (∀ surface, Derives m id [.s .u,.s .bh] (afterWord .au (.base .a)) [.s .p,.s .i] surface
      ↔ surface = [.s .u,.s .bh,.longA,.s .v,.s .a,.s .p,.s .i])

def OneToOne {α : Type} (f : α → α) : Prop := ∀ a b, f a = f b → a = b
def CoversPairs {α : Type} (seen : α → Prop) : Prop :=
  ∀ a b, a ≠ b → seen a ∨ seen b

def IdentifiesClaim (m : Matrix) : Prop :=
  ∀ seen : Slot → Prop,
    ((∀ order : Slot → Slot, OneToOne order →
      (∀ i, seen i → Derives m order (pre i) (insideA i) (post i) (published i)) →
      order = id) ↔ CoversPairs seen)

/-- The explanatory alternative compared here encodes the two articulatory
distinctions cited in the later commentaries as a four-cell feature table. -/
def featureOutput (i : Slot) : List Phone :=
  let first := match i with | .ai | .au => Phone.longA | _ => Phone.s .a
  let glide := match i with | .e | .ai => Sound.y | _ => Sound.v
  [first,.s glide]

def FeaturesClaim : Prop := ∀ i, featureOutput i = outputPair i

def PanelClaim : Prop :=
  Rule8237.RuleClaim ∧ SourceOrderClaim ∧ ScheduleClaim editorial ∧ ScheduleClaim printed ∧
  CaseClaim editorial ∧ CaseClaim printed ∧ LiteraryClaim editorial ∧ LiteraryClaim printed ∧
  IdentifiesClaim editorial ∧ IdentifiesClaim printed ∧ FeaturesClaim

end Panini.Project3.DoctoralPanel
