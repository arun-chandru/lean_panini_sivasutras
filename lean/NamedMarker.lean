import NamedMarkerSpec
import NamedInitial

/-! The cost of requiring one actual L endpoint in addition to the prescribed
initials. The other endpoint labels are unconstrained. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16000
set_option maxHeartbeats 16000000
namespace Panini.Project3.NamedMarker
open Panini.Project3.Edition Panini.Project3.NamedInitial Panini.Project3.RepairProof

/-- In a one-h word, any row that contains h and ends at the same boundary
as a row starting at h must include that entire second class. -/
theorem sharedEndpointForcesInclusion {w : List Sound} {finish : Nat}
    {initial : Sound} {outer inner : Sound → Prop}
    (one : hOccurrences w = 1)
    (r : EndsAt w initial outer finish) (h : EndsAt w .h inner finish)
    (containsH : outer .h) : ∀ s, inner s → outer s := by
  obtain ⟨l, _, _, _, lhs⟩ := r
  obtain ⟨u, _, _, atH, rhs⟩ := h
  obtain ⟨p, lp, _, hp⟩ := (lhs .h).mp containsH
  have eq := eq_index_of_only_h (by omega : hOccurrences w ≤ 1) hp atH
  intro s hs
  obtain ⟨j, uj, bound, atS⟩ := (rhs s).mp hs
  exact (lhs s).mpr ⟨j, by omega, bound, atS⟩

private def removed : List Key := [.jhaL, .shaL, .haSh, .haL]

private def start : Key → Nat
  | .raL => 11
  | .vaL => 10
  | _ => 0

private def block (w : List Sound) (lo hi : Nat) : List Sound :=
  (List.range hi).filterMap (fun i => if lo ≤ i then w[i]? else none)

private theorem blockMembers (w : List Sound) (lo hi : Nat) (s : Sound) :
    s ∈ block w lo hi ↔ ∃ i, lo ≤ i ∧ i < hi ∧ w[i]? = some s := by
  constructor
  · intro mem
    obtain ⟨i, below, found⟩ := List.mem_filterMap.mp mem
    by_cases above : lo ≤ i
    · exact ⟨i, above, List.mem_range.mp below, by simpa [above] using found⟩
    · simp [above] at found
  · rintro ⟨i, above, below, eq⟩
    exact List.mem_filterMap.mpr ⟨i, List.mem_range.mpr below, by simpa [above] using eq⟩

private def checked (m : Matrix) (k : Key) : Prop :=
  start k < 42 ∧ 42 ≤ witness.length ∧ witness[start k]? = some (reading k).initial ∧
  ∀ s, m k s ↔ s ∈ block witness (start k) 42

private instance (m : Matrix) [∀ k s, Decidable (m k s)] (k : Key) :
    Decidable (checked m k) := by unfold checked; infer_instance

private theorem quartet (m : Matrix) (upper : NamedCovers m omissions witness)
    (cert : ∀ k, k ∉ removed → (reading k).stop = .l → checked m k) :
    SharedLFeasible m removed := by
  refine ⟨witness, 42, witnessSize.2, ⟨upper.1, ?_⟩, ?_⟩
  · intro k kept
    apply upper.2 k
    intro member
    apply kept
    simp [omissions] at member
    rcases member with rfl | rfl | rfl <;> decide
  · intro k kept endL
    obtain ⟨lt, bound, first, cells⟩ := cert k kept endL
    exact ⟨start k, lt, bound, first,
      fun s => (cells s).trans (blockMembers witness (start k) 42 s)⟩

private theorem minimum (m : Matrix) (named : NamedMinimumClaim m)
    (hInRa : m .raL .h) (yInHa : m .haL .y) (yNotRa : ¬ m .raL .y)
    (found : SharedLFeasible m removed) : SharedLMinimumClaim m := by
  refine ⟨?_, found⟩
  intro xs ok
  by_cases small : xs.length ≤ 3
  · obtain ⟨w, finish, one, covers, shared⟩ := ok
    have only := (named xs small).mp ⟨w, covers, one⟩
    have keepRa : Key.raL ∉ xs := fun x => (by decide :
      ¬ (Key.raL = .jhaL ∨ Key.raL = .shaL ∨ Key.raL = .haSh)) ((only _).mp x)
    have keepHa : Key.haL ∉ xs := fun x => (by decide :
      ¬ (Key.haL = .jhaL ∨ Key.haL = .shaL ∨ Key.haL = .haSh)) ((only _).mp x)
    have incl := sharedEndpointForcesInclusion one (shared .raL keepRa rfl)
      (shared .haL keepHa rfl) hInRa
    exact (yNotRa (incl .y yInHa)).elim
  · omega

theorem editorialMinimum : SharedLMinimumClaim editorial :=
  minimum editorial NamedInitial.editorialMinimum (by decide) (by decide) (by decide)
    (quartet editorial editorialWitness (by intro k; cases k <;> decide))

theorem printedMinimum : SharedLMinimumClaim printed :=
  minimum printed NamedInitial.printedMinimum (by decide) (by decide) (by decide)
    (quartet printed printedWitness (by intro k; cases k <;> decide))

end Panini.Project3.NamedMarker
