import NamedInitialSpec

/-! A single occurrence of final marker L. Its position is a boundary between
sounds. Every surviving row whose spelling ends in L must use that same
boundary. Other final markers remain independent. -/
set_option autoImplicit false
namespace Panini.Project3

/-- The nonempty interval [start,finish) starts with the prescribed sound and
contains exactly the indicated class. The upper boundary is fixed externally. -/
def EndsAt (w : List Sound) (initial : Sound) (row : Sound → Prop) (finish : Nat) : Prop :=
  ∃ start : Nat, start < finish ∧ finish ≤ w.length ∧ w[start]? = some initial ∧
    ∀ s, row s ↔ ∃ i, start ≤ i ∧ i < finish ∧ w[i]? = some s

def SharedLFeasible (m : Matrix) (omitted : List Key) : Prop :=
  ∃ (w : List Sound) (finish : Nat),
    hOccurrences w = 1 ∧ NamedCovers m omitted w ∧
    ∀ k, k ∉ omitted → (reading k).stop = .l →
      EndsAt w (reading k).initial (m k) finish

/-- The minimum is four. The named list is one optimum; no uniqueness is claimed. -/
def SharedLMinimumClaim (m : Matrix) : Prop :=
  (∀ omitted : List Key, SharedLFeasible m omitted → 4 ≤ omitted.length) ∧
  SharedLFeasible m [.jhaL, .shaL, .haSh, .haL]

end Panini.Project3
