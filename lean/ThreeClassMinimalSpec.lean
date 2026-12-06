import ThreeClassSpec

set_option autoImplicit false
namespace Panini.Project3.ThreeClass

/-- A complete finite listing, with any multiplicities, can be reordered
to realize any two nonempty sets as contiguous blocks. -/
def TwoSetClaim : Prop :=
  ∀ (α : Type) (alphabet : List α) (p q : α → Prop), CompleteWord alphabet →
    (∃ x, p x) → (∃ x, q x) →
    ∃ w, w.Perm alphabet ∧ Realizes w p ∧ Realizes w q

/-- Whichever one of the three requirements is omitted, 42 positions suffice
for the other two on a full Sanskrit inventory with exactly one h. -/
def ProperSubsystemClaim (m : Matrix) : Prop :=
  ∀ omitted : Row, MinimumLength (fun w => CompleteWord w ∧ hOccurrences w = 1 ∧
    ∀ r : Row, r ≠ omitted → Realizes w (m (fiveKey (five r)))) 42

end Panini.Project3.ThreeClass
