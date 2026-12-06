import Spec

/-! Exact interval drawings with repeated object labels and individual copy budgets.
Coordinates are ranks of occupied points. Each interval uses inclusive endpoints.
A label need only have one occurrence inside a row's interval. -/
set_option autoImplicit false
namespace Panini.Project3.DoctoralDiagram

def Word {A R : Type} (inc : R → A → Prop) (w : List A) : Prop :=
  CompleteWord w ∧ ∀ r, Realizes w (inc r)

def Drawing {A R : Type} (inc : R → A → Prop) (w : List A) : Prop :=
  (∀ x : A, ∃ i : Nat, w[i]? = some x) ∧
  ∃ left right : R → Nat, ∀ r,
    left r ≤ right r ∧ right r < w.length ∧
    ∀ x, inc r x ↔ ∃ i : Nat, left r ≤ i ∧ i ≤ right r ∧ w[i]? = some x

/-- The same ordered occurrences serve both directions; ranks and their
multiplicities are preserved. No finiteness assumption on the set of rows. -/
def CorrespondenceClaim : Prop :=
  ∀ (A R : Type) (inc : R → A → Prop) (w : List A), Word inc w ↔ Drawing inc w

def Budgeted {A R : Type} [DecidableEq A] (inc : R → A → Prop) (cap : A → Nat) : Prop :=
  ∃ w, Word inc w ∧ ∀ x, w.count x ≤ cap x

/-- Rows on a fiber agree exactly. The finite nonempty fiber catalogue lists
each label once. The quotient copy count must respect every member's budget,
equivalently their minimum. Zero is allowed as an individual budget. -/
def ClarificationClaim : Prop :=
  ∀ (A G R : Type) [DecidableEq A] [DecidableEq G]
    (group : A → G) (members : G → List A) (inc : R → G → Prop) (cap : A → Nat),
    (∀ g, members g ≠ []) → (∀ g, (members g).Nodup) →
    (∀ g x, x ∈ members g ↔ group x = g) →
    (Budgeted (fun r x => inc r (group x)) cap ↔
      ∃ w : List G, Word inc w ∧ ∀ x : A, w.count (group x) ≤ cap x)

end Panini.Project3.DoctoralDiagram
