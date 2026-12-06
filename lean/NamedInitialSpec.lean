import Spec

/-! One-h counterfactual preserving each row's pronounced initial.
The source-designated initial is shared by both membership profiles, including
the editorial ṅ for row 18. Right endpoints can be chosen independently. -/
set_option autoImplicit false
namespace Panini.Project3

/-- The required block is nonempty, begins with the prescribed sound, and has
exactly the target membership. -/
def StartsWithRealization (w : List Sound) (initial : Sound) (target : Sound → Prop) : Prop :=
  ∃ left tail right : List Sound, w = left ++ (initial :: tail) ++ right ∧
    ∀ s, s ∈ initial :: tail ↔ target s

def NamedCovers (m : Matrix) (omitted : List Key) (w : List Sound) : Prop :=
  CompleteWord w ∧ ∀ k, k ∉ omitted → StartsWithRealization w (reading k).initial (m k)

def NamedFeasible (m : Matrix) (omitted : List Key) : Prop :=
  ∃ w, NamedCovers m omitted w ∧ hOccurrences w = 1

/-- In any omission list of length at most three, feasibility is equivalent
to omitting exactly these three distinct keys. List order is immaterial. -/
def NamedMinimumClaim (m : Matrix) : Prop :=
  ∀ omitted : List Key, omitted.length ≤ 3 →
    (NamedFeasible m omitted ↔
      ∀ k : Key, k ∈ omitted ↔ k = .jhaL ∨ k = .shaL ∨ k = .haSh)

end Panini.Project3
