import DoctoralQuartetSpec
import DoctoralAddressCore
import DoctoralMarker

set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000
namespace Panini.Project3.AllMarkers
open Edition

/-- A sound y excluded by an entire terminal suffix must occur strictly before
its start. If the suffix contains the only h, and h already occurs by the R
marker, a surviving row from y to R necessarily contains h. -/
private theorem suffixConflict {w : List Sound} {before : Nat} {initial : Sound}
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

private theorem uniqueness (witness : Layout) (names : Key → Spelling) (m : Matrix)
    (found : Fits witness names m damaged)
    (agree : ∀ k ∈ criticalRows, names k = sourceName k ∧ ∀ s, m k s ↔ Edition.editorial k s)
    (early : ∀ l xs, Fits l names m xs → xs.length ≤ 4 → Sound.h ∈ l.word.take (l.finish 12))
    (yr : (names .yaR).initial = .y ∧ slot (names .yaR) = 12 ∧ ¬ m .yaR .h)
    (outer : ∀ k ∈ damaged, slot (names k) = 13 ∧ m k .h ∧ ¬ m k .y) :
    QuartetClaim witness names m := by
  refine ⟨found,?_⟩
  intro xs small
  constructor
  · rintro ⟨l,fit⟩
    have kept : Key.yaR ∉ xs := by
      intro present
      have n : 4 ≤ (xs.erase .yaR).length := by
        apply criticalFromFits fit agree
        intro t hcrit gone member
        have different : t ≠ .yaR := by
          intro eq
          subst t
          exact (by decide : Key.yaR ∉ criticalRows) hcrit
        exact gone ((List.mem_erase_of_ne different).mpr member)
      rw [List.length_erase_of_mem present] at n
      omega
    have yrOK := (fit.2.2.2 .yaR kept).toEndsAt
    rw [yr.1,yr.2.1] at yrOK
    have allFour (k : Key) (member : k ∈ damaged) : k ∈ xs := by
      by_cases gone : k ∈ xs
      · exact gone
      · have r := (fit.2.2.2 _ gone).toEndsAt
        obtain ⟨finish,contains,excludes⟩ := outer _ member
        rw [finish,fit.1.2.2] at r
        exact (suffixConflict fit.2.2.1 (early _ _ fit small) r yrOK contains excludes yr.2.2).elim
    have four := requiredLength damaged xs (by decide) allFour
    change 4 ≤ xs.length at four
    refine ⟨by omega,fun k => ⟨?_, allFour k⟩⟩
    intro member
    by_cases inD : k ∈ damaged
    · exact inD
    · have nd : (k :: damaged).Nodup := List.nodup_cons.mpr ⟨inD,by decide⟩
      have incl : ∀ t ∈ (k :: damaged), t ∈ xs := by
        intro t ht
        rcases List.mem_cons.mp ht with rfl | hd
        · exact member
        · exact allFour t hd
      have n := requiredLength _ _ nd incl
      change 5 ≤ xs.length at n
      omega
  · rintro ⟨_,same⟩
    exact ⟨witness,found.1,found.2.1,found.2.2.1,
      fun k outside => found.2.2.2 k (fun hd => outside ((same k).mpr hd))⟩

theorem sourceQuartet : QuartetClaim wordSource sourceName Edition.editorial :=
  uniqueness _ _ _ sourceWitness (fun _ _ => ⟨rfl,fun _ => Iff.rfl⟩)
    (fun _ _ h small => (sourceLengthLower h small).1 .h) (by decide) (by decide)

theorem figureQuartet : QuartetClaim wordFigure figureName Edition.printed := by
  apply uniqueness _ _ _ figureWitness
  · intro k hin
    refine ⟨?_,printedCritical _ hin⟩
    cases k <;> first | rfl | exact (by decide : ¬ _) hin | contradiction
  · exact fun _ _ h small => (figureLengthLower h small).1 .h
  · decide
  · decide

end Panini.Project3.AllMarkers
