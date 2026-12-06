import DoctoralQuartet
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 16000
set_option maxHeartbeats 12000000
namespace Panini.Project3.AllMarkers
open Edition

def ReviewFits (l : Layout) (names : Key → Spelling) (m : Matrix) (xs : List Key) : Prop :=
  Lawful l ∧ CompleteWord l.word ∧ hOccurrences l.word = 1 ∧
  ∀ k, k ∉ xs → EndsAt l.word (names k).initial (m k) (l.finish (slot (names k)))

def ReviewClaim (witness : Layout) (names : Key → Spelling) (rows : Matrix) : Prop :=
  ReviewFits witness names rows damaged ∧ ∀ omissions : List Key, omissions.length ≤ 4 →
    ((∃ layout : Layout, ReviewFits layout names rows omissions) ↔
     omissions.length = 4 ∧ ∀ k : Key, k ∈ omissions ↔ k ∈ damaged)

private theorem weaker {l : Layout} {n : Key → Spelling} {m : Matrix} {xs : List Key}
    (fit : Fits l n m xs) : ReviewFits l n m xs :=
  ⟨fit.1, fit.2.1, fit.2.2.1, fun k hk => (fit.2.2.2 k hk).toEndsAt⟩

private theorem endNamed {w : List Sound} {initialSound : Sound} {r : Sound → Prop} {n : Nat}
    (h : EndsAt w initialSound r n) : StartsWithRealization w initialSound r := by
  obtain ⟨lo,lt,_,first,cells⟩ := h
  let blk := (w.take n).drop lo
  have member (s : Sound) : s ∈ blk ↔ r s := by
    rw [cells]
    constructor
    · intro hm
      obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp hm
      unfold blk at e
      rw [List.getElem?_drop,List.getElem?_take] at e
      split at e
      · rename_i hh
        exact ⟨lo + j,by omega,hh,e⟩
      · contradiction
    · rintro ⟨idx,above,below,atS⟩
      refine List.mem_iff_getElem?.mpr ⟨idx - lo, ?_⟩
      unfold blk
      simpa [List.getElem?_drop,Nat.add_sub_of_le above,List.getElem?_take,below] using atS
  have head : blk.head? = some initialSound := by simpa [blk,List.head?_drop,List.getElem?_take,lt] using first
  have eq : w = ((w.take n).take lo ++ blk) ++ w.drop n := by
    unfold blk
    rw [List.take_append_drop, List.take_append_drop]
  cases shape : blk with
  | nil => simp [shape] at head
  | cons z tail =>
    have eqi : z = initialSound := by simpa [shape] using head
    subst z
    exact ⟨_,tail,_,by simpa [shape,List.append_assoc] using eq,
      by intro s; simpa [shape] using (member s)⟩

private theorem reviewCritical {l : Layout} {names : Key → Spelling} {m : Matrix} {xs t : List Key}
    (fit : ReviewFits l names m xs)
    (agree : ∀ k ∈ criticalRows, names k = sourceName k ∧ ∀ s, m k s ↔ Edition.editorial k s)
    (keep : ∀ k ∈ criticalRows, k ∉ t → k ∉ xs) : 4 ≤ t.length := by
  have row (k : Key) (inside : k ∈ criticalRows) (ok : k ∉ t) :
      EndsAt l.word (sourceName k).initial (Edition.editorial k) (l.finish (slot (sourceName k))) := by
    obtain ⟨name,cells⟩ := agree k inside
    have h := fit.2.2.2 k (keep k inside ok)
    rw [name] at h
    obtain ⟨j,lt,le,hit,rr⟩ := h
    exact ⟨j,lt,le,hit,fun s => (cells s).symm.trans (rr s)⟩
  exact criticalLower fit.2.2.1 (fun k p hk => endNamed (row k p hk))
    (fun hk => row .raL (by decide) hk) (fun hk => row .haL (by decide) hk)

private def earlyRows : List Key := [.aT,.aNSecond,.aM,.iN,.aSh]

private theorem earlyH {l : Layout} {names : Key → Spelling} {m : Matrix} {xs : List Key}
    (fit : ReviewFits l names m xs) (small : xs.length ≤ 4)
    (cert : ∀ k ∈ earlyRows, (slot (names k)).val < (12 : Fin 14).val ∧ m k .h) :
    Sound.h ∈ l.word.take (l.finish 12) := by
  have kept : ∃ k ∈ earlyRows, k ∉ xs := by
    apply Classical.byContradiction
    intro bad
    have incl : ∀ k ∈ earlyRows, k ∈ xs := by
      intro k hk
      apply Classical.byContradiction
      intro absent
      exact bad ⟨k,hk,absent⟩
    have size := Edition.requiredLength earlyRows xs (by decide) incl
    change 5 ≤ xs.length at size
    omega
  obtain ⟨k,member,keep⟩ := kept
  obtain ⟨pre,inc⟩ := cert k member
  obtain ⟨_,_,_,_,cells⟩ := fit.2.2.2 k keep
  obtain ⟨pos,_,lt,hit⟩ := (cells .h).mp inc
  have ltR := fit.1.2.1 _ _ pre
  exact List.mem_iff_getElem?.mpr ⟨pos,by simpa [List.getElem?_take,show pos < l.finish 12 by omega] using hit⟩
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
    (found : ReviewFits witness names m damaged)
    (agree : ∀ k ∈ criticalRows, names k = sourceName k ∧ ∀ s, m k s ↔ Edition.editorial k s)
    (early : ∀ l xs, ReviewFits l names m xs → xs.length ≤ 4 → Sound.h ∈ l.word.take (l.finish 12))
    (yr : (names .yaR).initial = .y ∧ slot (names .yaR) = 12 ∧ ¬ m .yaR .h)
    (outer : ∀ k ∈ damaged, slot (names k) = 13 ∧ m k .h ∧ ¬ m k .y) :
    ReviewClaim witness names m := by
  refine ⟨found,?_⟩
  intro xs small
  constructor
  · rintro ⟨l,fit⟩
    have kept : Key.yaR ∉ xs := by
      intro present
      have n : 4 ≤ (xs.erase .yaR).length := by
        apply reviewCritical fit agree
        intro t hcrit gone member
        have different : t ≠ .yaR := by
          intro eq
          subst t
          exact (by decide : Key.yaR ∉ criticalRows) hcrit
        exact gone ((List.mem_erase_of_ne different).mpr member)
      rw [List.length_erase_of_mem present] at n
      omega
    have yrOK := fit.2.2.2 .yaR kept
    rw [yr.1,yr.2.1] at yrOK
    have allFour (k : Key) (member : k ∈ damaged) : k ∈ xs := by
      by_cases gone : k ∈ xs
      · exact gone
      · have r := fit.2.2.2 _ gone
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

theorem reviewWeakSource : ReviewClaim wordSource sourceName Edition.editorial :=
  uniqueness _ _ _ (weaker sourceWitness) (fun _ _ => ⟨rfl,fun _ => Iff.rfl⟩)
    (fun _ _ h small => earlyH h small (by decide)) (by decide) (by decide)

theorem reviewWeakFigure : ReviewClaim wordFigure figureName Edition.printed := by
  apply uniqueness _ _ _ (weaker figureWitness)
  · intro k hin
    refine ⟨?_,printedCritical _ hin⟩
    cases k <;> first | rfl | exact (by decide : ¬ _) hin | contradiction
  · exact fun _ _ h small => earlyH h small (by decide)
  · decide
  · decide

#print axioms reviewWeakSource
#print axioms reviewWeakFigure
end Panini.Project3.AllMarkers
