import NamedInitialSpec
import IntervalObstruction

/-! Two obstructions for exact intervals through a single h when their first
sounds are prescribed. All bounds below range over arbitrary finite words. -/
set_option autoImplicit false
set_option warningAsError true
namespace Panini.Project3.NamedInitial
open Panini.Project3.RepairProof

private def HasSpan (w : List Sound) (target : Sound → Prop) (lo hi : Nat) : Prop :=
  ∀ x, target x ↔ ∃ i, lo ≤ i ∧ i < hi ∧ w[i]? = some x

private theorem positions {w : List Sound} {firstSound : Sound} {target : Sound → Prop}
    (r : StartsWithRealization w firstSound target) :
    ∃ lo hi, w[lo]? = some firstSound ∧ HasSpan w target lo hi := by
  rcases r with ⟨left, tail, right, rfl, decode⟩
  let block := firstSound :: tail
  have inside (i : Nat) (lb : left.length ≤ i) (ub : i < left.length + block.length) :
      (left ++ block ++ right)[i]? = block[i-left.length]? := by
    rw [List.getElem?_append_left (by simpa using ub), List.getElem?_append_right lb]
  refine ⟨left.length, left.length + block.length, ?_, ?_⟩
  · rw [inside _ (Nat.le_refl _) (by simp [block])]
    simp [block]
  intro x
  constructor
  · intro hx
    obtain ⟨i, ei⟩ := List.mem_iff_getElem?.mp ((decode x).mpr hx)
    have hi : i < block.length := (List.getElem?_eq_some_iff.mp ei).choose
    refine ⟨left.length+i, by omega, by omega, ?_⟩
    rw [inside _ (by omega) (by omega)]
    simpa using ei
  · rintro ⟨i, lb, ub, eq⟩
    exact (decode x).mp (List.mem_iff_getElem?.mpr
      ⟨i-left.length, (inside i lb ub).symm.trans eq⟩)

/-- If neither row contains the other's required initial, they cannot both
contain the unique h. -/
theorem incompatibleStarts {w : List Sound} {firstSound secondSound : Sound} {p q : Sound → Prop}
    (one : hOccurrences w = 1) (rp : StartsWithRealization w firstSound p)
    (rq : StartsWithRealization w secondSound q) (ph : p .h) (qh : q .h)
    (noB : ¬ p secondSound) (noA : ¬ q firstSound) : False := by
  obtain ⟨pl, pr, atA, ps⟩ := positions rp
  obtain ⟨ql, qr, atB, qs⟩ := positions rq
  obtain ⟨u, pu, up, hu⟩ := (ps .h).mp ph
  obtain ⟨v, qv, vq, hv⟩ := (qs .h).mp qh
  have same := eq_index_of_only_h (by omega : hOccurrences w ≤ 1) hu hv
  by_cases starts : pl ≤ ql
  · exact noB ((ps secondSound).mpr ⟨ql, starts, by omega, atB⟩)
  · exact noA ((qs firstSound).mpr ⟨pl, by omega, by omega, atA⟩)

/-- Q cannot contain the unique h, exclude P's initial and include s, while
the row starting at h must contain that sound and exclude s, P excludes s and Q
excludes that sound. Its whole interval would be forced inside Q. -/
theorem trappedHubRow {w : List Sound} {firstSound secondSound s insideSound : Sound} {p q r : Sound → Prop}
    (one : hOccurrences w = 1) (rp : StartsWithRealization w firstSound p)
    (rq : StartsWithRealization w secondSound q) (rr : StartsWithRealization w .h r)
    (ph : p .h) (qh : q .h) (noA : ¬ q firstSound) (hasS : q s)
    (noPS : ¬ p s) (noRS : ¬ r s) (hasY : r insideSound) (noQY : ¬ q insideSound) : False := by
  obtain ⟨pl, pr, atA, ps⟩ := positions rp
  obtain ⟨ql, qr, _, qs⟩ := positions rq
  obtain ⟨rl, re, atH, rs⟩ := positions rr
  obtain ⟨u, pu, up, hu⟩ := (ps .h).mp ph
  obtain ⟨v, qv, vq, hv⟩ := (qs .h).mp qh
  have h1 := eq_index_of_only_h (by omega : hOccurrences w ≤ 1) hu atH
  have h2 := eq_index_of_only_h (by omega : hOccurrences w ≤ 1) hv atH
  obtain ⟨i, qi, iq, atS⟩ := (qs s).mp hasS
  obtain ⟨j, rj, jr, atY⟩ := (rs insideSound).mp hasY
  have starts : pl < ql := by
    by_cases left : pl < ql
    · exact left
    · exact (noA ((qs firstSound).mpr ⟨pl, by omega, by omega, atA⟩)).elim
  have afterP : pr ≤ i := by
    by_cases outside : pr ≤ i
    · exact outside
    · exact (noPS ((ps s).mpr ⟨i, by omega, by omega, atS⟩)).elim
  have afterR : re ≤ i := by
    by_cases outside : re ≤ i
    · exact outside
    · exact (noRS ((rs s).mpr ⟨i, by omega, by omega, atS⟩)).elim
  exact noQY ((qs insideSound).mpr ⟨j, by omega, by omega, atY⟩)

end Panini.Project3.NamedInitial
