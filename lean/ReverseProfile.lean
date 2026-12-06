import DoctoralMarker
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 10000000
namespace Panini.Project3.AllMarkers
open Edition
theorem reverseWitnessTest : Fits wordFigure figureName Edition.editorial (.row28 :: damaged) ∧ wordFigure.word.length = 43 := by
  refine ⟨⟨figureWitness.1, figureWitness.2.1, figureWitness.2.2.1, ?_⟩, Panini.Project3.AllMarkers.printed.2.2.1⟩
  intro k hk
  have h1 : k ≠ .row28 := fun h => hk (List.mem_cons.mpr (Or.inl h))
  have h2 := figureWitness.2.2.2 k (fun h => hk (List.mem_cons.mpr (Or.inr h)))
  refine ⟨h2.1,h2.2.1,h2.2.2.1,fun s => ?_⟩
  have e := figureAgreement.2 k s
  simp [h1] at e
  exact e.symm.trans (h2.2.2.2 s)
#print axioms reverseWitnessTest

private theorem reverseNest {w : List Sound} {end_ : Nat} {firstSound secondSound : Sound} {p q : Sound → Prop}
    (left : EndsAt w firstSound p end_) (right : EndsAt w secondSound q end_) :
    (∀ x, p x → q x) ∨ (∀ x, q x → p x) := by
  obtain ⟨i, _, _, _, first⟩ := left
  obtain ⟨j, _, _, _, second⟩ := right
  by_cases earlier : i ≤ j
  · right
    intro x hx
    obtain ⟨pos, lo, hi, eq⟩ := (second x).mp hx
    exact (first x).mpr ⟨pos, by omega, hi, eq⟩
  · left
    intro x hx
    obtain ⟨pos, lo, hi, eq⟩ := (first x).mp hx
    exact (second x).mpr ⟨pos, by omega, hi, eq⟩
private theorem reverseSuffix {w : List Sound} {before : Nat} {initial : Sound}
    {outer inner : Sound → Prop} (one : hOccurrences w = 1)
    (evidence : Sound.h ∈ w.take before)
    (suffixRow : EndsAt w initial outer w.length) (earlyRow : EndsAt w .y inner before)
    (contains : outer .h) (excludes : ¬ outer .y) (noH : ¬ inner .h) : False := by
  obtain ⟨lo,_,_,_,outerCells⟩ := suffixRow
  obtain ⟨y,ylt,cap,atY,innerCells⟩ := earlyRow
  have beforeStart : y < lo := by
    by_cases after : lo ≤ y
    · exact (excludes ((outerCells .y).mpr ⟨y,after,by omega,atY⟩)).elim
    · omega
  obtain ⟨lastH,after,_,atLast⟩ := (outerCells .h).mp contains
  obtain ⟨p,e⟩ := List.mem_iff_getElem?.mp evidence
  rw [List.getElem?_take] at e
  split at e
  · rename_i early
    have ids := RepairProof.eq_index_of_only_h (by omega : hOccurrences w ≤ 1) atLast e
    exact noH ((innerCells .h).mpr ⟨p,by omega,early,e⟩)
  · contradiction
theorem reverseOmissionsTest {l : Layout} {xs : List Key}
    (fit : Fits l figureName Edition.editorial xs) (small : xs.length ≤ 5) :
    xs.length = 5 ∧ ∀ k : Key, k ∈ xs ↔ k ∈ (.row28 :: damaged) := by
  have two (a b : Key) (diff : a ≠ b) (outA : a ∉ criticalRows) (outB : b ∉ criticalRows)
      (ha : a ∈ xs) (hb : b ∈ xs) : False := by
    have hb' : b ∈ xs.erase a := (List.mem_erase_of_ne (Ne.symm diff)).mpr hb
    have len : 4 ≤ ((xs.erase a).erase b).length := by
      apply criticalFromFits fit
      · intro t ht
        refine ⟨?_,fun _ => Iff.rfl⟩
        cases t <;> first | rfl | exact (by decide : ¬ _) ht | contradiction
      · intro t ht notin mem
        have neA : t ≠ a := fun eq => outA (eq ▸ ht)
        have neB : t ≠ b := fun eq => outB (eq ▸ ht)
        exact notin ((List.mem_erase_of_ne neB).mpr ((List.mem_erase_of_ne neA).mpr mem))
    rw [List.length_erase_of_mem hb',List.length_erase_of_mem ha] at len
    omega
  have gone : Key.row28 ∈ xs := by
    apply Classical.byContradiction
    intro keep
    have r := (fit.2.2.2 _ keep).toEndsAt
    have find (k : Key) (same : slot (figureName k) = slot (figureName .row28))
        (one : Edition.editorial k .b) (abs : ¬ Edition.editorial k .bh) : k ∈ xs := by
      apply Classical.byContradiction
      intro keepK
      have o := (fit.2.2.2 _ keepK).toEndsAt
      rw [same] at o
      rcases reverseNest r o with sub | sub
      · exact abs (sub .bh (by decide))
      · exact (by decide : ¬ Edition.editorial .row28 .b) (sub .b one)
    exact two .jaSh .baSh (by decide) (by decide) (by decide)
      (find .jaSh rfl (by decide) (by decide)) (find .baSh rfl (by decide) (by decide))
  have y : Key.yaR ∉ xs := two .row28 .yaR (by decide) (by decide) (by decide) gone
  have yr := (fit.2.2.2 _ y).toEndsAt
  change EndsAt l.word .y (Edition.editorial .yaR) (l.finish 12) at yr
  let hh : List Key := [.aT,.aNSecond,.aM,.aSh,.iN,.haSh]
  have early : Sound.h ∈ l.word.take (l.finish 12) := by
    have existsK : ∃ k ∈ hh, k ∉ xs := by
      apply Classical.byContradiction
      intro no
      have allIn : ∀ k ∈ hh, k ∈ xs := by
        intro k hk
        apply Classical.byContradiction
        intro absent
        exact no ⟨k,hk,absent⟩
      have len := requiredLength hh xs (by decide) allIn
      change 6 ≤ xs.length at len
      omega
    obtain ⟨k,hk,present⟩ := existsK
    have cert : ∀ t ∈ hh, Edition.editorial t .h ∧ (slot (figureName t)).val < (12 : Fin 14).val := by decide
    obtain ⟨contains,lt⟩ := cert k hk
    have r := (fit.2.2.2 _ present).2.2.2 .h
    have hit : Sound.h ∈ l.word.take (l.finish (slot (figureName k))) := List.mem_of_mem_drop (r.mp contains)
    exact (List.take_prefix_take_left (Nat.le_of_lt (fit.1.2.1 _ _ lt))).subset hit
  have allIn : ∀ k ∈ (Key.row28 :: damaged), k ∈ xs := by
    intro k hk
    rcases List.mem_cons.mp hk with eq | hd
    · simpa [eq] using gone
    · apply Classical.byContradiction
      intro omitted
      have ok := (fit.2.2.2 _ omitted).toEndsAt
      have cert : ∀ t ∈ damaged, slot (figureName t) = 13 ∧ Edition.editorial t .h ∧ ¬ Edition.editorial t .y := by decide
      obtain ⟨atL,contains,excludes⟩ := cert k hd
      rw [atL,fit.1.2.2] at ok
      exact reverseSuffix fit.2.2.1 early ok yr contains excludes (by decide)
  have len := requiredLength (.row28 :: damaged) xs (by decide) allIn
  change 5 ≤ xs.length at len
  refine ⟨by omega,fun k => ⟨?_,allIn k⟩⟩
  intro ink
  apply Classical.byContradiction
  intro out
  have nd : (k :: .row28 :: damaged).Nodup := List.nodup_cons.mpr ⟨out,by decide⟩
  have incl : ∀ t ∈ (k :: .row28 :: damaged), t ∈ xs := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl | other
    · exact ink
    · exact allIn t other
  have n := requiredLength _ _ nd incl
  change 6 ≤ xs.length at n
  omega
#print axioms reverseOmissionsTest
end Panini.Project3.AllMarkers
