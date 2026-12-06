import DoctoralQuartet
import DoctoralFinal

/-! Arbitrary first-thirteen-line prefixes in the original first-start model.
All boundaries are exclusive. The first thirteen cuts stay fixed. L is placed
at the end of each proposed completion. Both documentary profiles are covered. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

namespace Panini.Project3.AllMarkers.ArbitraryPrefix
open Edition

/-- A prefix through R, with the end of each of its thirteen lines.
The existence of a fitting completion enforces nonempty lines. -/
structure Prefix where
  word : List Sound
  cut : Fin 13 → Nat
  atR : cut 12 = word.length

def complete (p : Prefix) (tail : List Sound) : Layout :=
  ⟨p.word ++ tail, fun t =>
    if h : t.val < 13 then p.cut ⟨t.val,h⟩ else (p.word ++ tail).length⟩

/-- Existence of a fit spending at most four omitted indexed requirements. -/
def Admits (l : Layout) (names : Key → Spelling) (m : Matrix) : Prop :=
  ∃ xs : List Key, xs.length ≤ 4 ∧ Fits l names m xs

def PrefixClaim (names : Key → Spelling) (m : Matrix) : Prop :=
  ∀ p : Prefix, (∃ tail, Admits (complete p tail) names m) →
    ∀ tail, Admits (complete p tail) names m ↔
      tail ≠ [] ∧ ∀ s ∈ tail, s ∈ eligibleFinals

private def names (fig : Bool) := if fig then figureName else sourceName
private def matrix (fig : Bool) := if fig then Edition.printed else Edition.editorial

private theorem optimal (fig : Bool) (l : Layout) :
    Admits l (names fig) (matrix fig) ↔ Fits l (names fig) (matrix fig) damaged := by
  constructor
  · rintro ⟨xs,small,fit⟩
    have same : ∀ k, k ∈ xs ↔ k ∈ damaged := by
      cases fig
      · exact ((sourceQuartet.2 xs small).mp ⟨l,fit⟩).2
      · exact ((figureQuartet.2 xs small).mp ⟨l,fit⟩).2
    exact ⟨fit.1,fit.2.1,fit.2.2.1,fun k kept => fit.2.2.2 k (fun h => kept ((same k).mp h))⟩
  · exact fun fit => ⟨damaged,by decide,fit⟩

private theorem byR {fig : Bool} {l : Layout} (fit : Fits l (names fig) (matrix fig) damaged) :
    CompleteWord (l.word.take (l.finish 12)) := by
  cases fig
  · exact (sourceLengthLower fit (by decide)).1
  · exact (figureLengthLower fit (by decide)).1

@[simp] private theorem endR (p : Prefix) (tail : List Sound) :
    (complete p tail).finish 12 = p.word.length := by
  exact p.atR

@[simp] private theorem endL (p : Prefix) (tail : List Sound) :
    (complete p tail).finish 13 = (p.word ++ tail).length := rfl

private theorem endEarly (p : Prefix) (old tail : List Sound) (t : Fin 14) (before : t.val < 13) :
    (complete p old).finish t = (complete p tail).finish t := by simp [complete,before]

private theorem endBound {l : Layout} (law : Lawful l) (t : Fin 14) (before : t.val < 13) :
    l.finish t ≤ l.finish 12 := by
  by_cases atR : t = 12
  · simp [atR]
  · have lt : t.val < (12 : Fin 14).val := by
      have ne : t.val ≠ 12 := fun eq => atR (Fin.ext eq)
      change t.val < 12
      omega
    exact Nat.le_of_lt (law.2.1 _ _ lt)

private theorem prefixComplete {p : Prefix} {tail : List Sound} {fig : Bool}
    (fit : Fits (complete p tail) (names fig) (matrix fig) damaged) : CompleteWord p.word := by
  have h := byR fit
  rw [endR] at h
  change CompleteWord ((p.word ++ tail).take p.word.length) at h
  simpa [List.take_append_of_le_length (Nat.le_refl p.word.length)] using h

private def span (w : List Sound) (lo hi : Nat) := (w.take hi).drop lo

private theorem memSpan (w : List Sound) (lo hi : Nat) (s : Sound) :
    s ∈ span w lo hi ↔ ∃ j, lo ≤ j ∧ j < hi ∧ w[j]? = some s := by
  constructor
  · intro h
    obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp h
    unfold span at e
    rw [List.getElem?_drop, List.getElem?_take] at e
    split at e
    · rename_i hit
      exact ⟨lo+j,by omega,hit,e⟩
    · contradiction
  · rintro ⟨j,above,below,hit⟩
    refine List.mem_iff_getElem?.mpr ⟨j-lo,?_⟩
    simpa [span,List.getElem?_drop,Nat.add_sub_of_le above,List.getElem?_take,below] using hit

private theorem cells {l : Layout} {n : Spelling} {m : Sound → Prop}
    (ok : RowOK l n m) (s : Sound) :
    m s ↔ ∃ j, start l n ≤ j ∧ j < l.finish (slot n) ∧ l.word[j]? = some s :=
  (ok.2.2.2 s).trans (memSpan _ _ _ _)

private theorem core {fig : Bool} {l : Layout} (fit : Fits l (names fig) (matrix fig) damaged)
    (k : Key) (member : k ∈ [Key.aC,.aT,.yaR,.aL,.haL]) :
    RowOK l (sourceName k) (Edition.editorial k) := by
  have data : ∀ q ∈ [Key.aC,.aT,.yaR,.aL,.haL], names fig q = sourceName q ∧
      (∀ s, matrix fig q s ↔ Edition.editorial q s) ∧ q ∉ damaged := by
    cases fig <;> intro q h <;> cases q <;> first
    | exact ⟨rfl,fun _ => Iff.rfl,by decide⟩
    | exact ((by decide : ¬ _) h).elim
  obtain ⟨name,rows,kept⟩ := data k member
  have h := fit.2.2.2 k kept
  rw [name] at h
  exact ⟨h.1,h.2.1,h.2.2.1,fun s => (rows s).symm.trans (h.2.2.2 s)⟩

/-- At the first a and at the only h, the prefix ending at R already contains
the entire required L-row. In particular the first a need not begin the word. -/
private theorem saturated {fig : Bool} {l : Layout} (fit : Fits l (names fig) (matrix fig) damaged) :
    ∀ k ∈ [Key.aL,.haL], ∀ s, Edition.editorial k s ↔
      s ∈ span l.word (start l (sourceName k)) (l.finish 12) := by
  let a := start l (sourceName .aL)
  let hub := start l (sourceName .haL)
  let y := start l (sourceName .yaR)
  have ac := core fit .aC (by decide)
  have atRow := core fit .aT (by decide)
  have yr := core fit .yaR (by decide)
  have ha := core fit .haL (by decide)
  have atH : l.word[hub]? = some Sound.h := ha.2.2.1
  obtain ⟨i,ai,it,hit⟩ := (cells atRow .h).mp (by decide)
  have only := fit.2.2.1
  have same := RepairProof.eq_index_of_only_h (by omega : hOccurrences l.word ≤ 1) hit atH
  have ah : a ≤ hub := by change a ≤ i at ai; omega
  have hBefore : hub < l.finish 12 := by
    have before := fit.1.2.1 (4 : Fin 14) 12 (by decide)
    change i < l.finish 4 at it
    omega
  have hy : hub < y := by
    apply Nat.lt_of_not_ge
    intro wrong
    exact (by decide : ¬Edition.editorial .yaR .h) ((cells yr .h).mpr ⟨hub,wrong,hBefore,atH⟩)
  have cBefore := fit.1.2.1 (3 : Fin 14) 12 (by decide)
  have rBefore := fit.1.2.1 (12 : Fin 14) 13 (by decide)
  intro k hk s
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
  rcases hk with rfl | rfl
  · constructor
    · intro _
      rw [memSpan]
      have part : ∀ z : Sound, Edition.editorial .aC z ∨ z = .h ∨ Edition.editorial .yaR z := by decide
      rcases part s with vowel | rfl | cons
      · obtain ⟨j,aj,jc,atJ⟩ := (cells ac _).mp vowel
        change a ≤ j at aj
        change j < l.finish 3 at jc
        exact ⟨j,aj,by omega,atJ⟩
      · exact ⟨hub,ah,hBefore,atH⟩
      · obtain ⟨j,yj,jr,atJ⟩ := (cells yr _).mp cons
        change y ≤ j at yj
        exact ⟨j,Nat.le_trans ah (by omega),jr,atJ⟩
    · exact fun _ => (by decide : ∀ z, Edition.editorial .aL z) s
  · constructor
    · intro hs
      rw [memSpan]
      have part : ∀ z : Sound, Edition.editorial .haL z → z = .h ∨ Edition.editorial .yaR z := by decide
      rcases part s hs with rfl | cons
      · exact ⟨hub,Nat.le_refl _,hBefore,atH⟩
      · obtain ⟨j,yj,jr,atJ⟩ := (cells yr _).mp cons
        change y ≤ j at yj
        exact ⟨j,show hub ≤ j by omega,jr,atJ⟩
    · intro hs
      obtain ⟨j,hj,jr,atJ⟩ := (memSpan _ _ _ _).mp hs
      exact (cells ha _).mpr ⟨j,hj,show j < l.finish 13 by omega,atJ⟩

private def prefixStart (p : Prefix) (n : Spelling) : Nat :=
  (p.word.map soundId).idxOf (soundId n.initial)

private theorem startInfo {p : Prefix} (all : CompleteWord p.word) (n : Spelling) (tail : List Sound) :
    start (complete p tail) n = prefixStart p n ∧ prefixStart p n < p.word.length := by
  have occurs : soundId n.initial ∈ p.word.map soundId := List.mem_map.mpr ⟨_,all _,rfl⟩
  constructor
  · simp [start,complete,List.map_append,List.idxOf_append,occurs,prefixStart]
  · simpa [prefixStart] using List.idxOf_lt_length_iff.mpr occurs

private theorem finalBlock {p : Prefix} {n : Spelling} (all : CompleteWord p.word)
    (last : slot n = 13) (tail : List Sound) :
    block (complete p tail) n = p.word.drop (prefixStart p n) ++ tail := by
  unfold block
  rw [last,endL,(startInfo all n tail).1]
  change ((p.word ++ tail).take (p.word ++ tail).length).drop _ = _
  rw [List.take_length,List.drop_append_of_le_length (Nat.le_of_lt (startInfo all n tail).2)]

private theorem tailPositive {p : Prefix} {tail : List Sound} (law : Lawful (complete p tail)) :
    0 < tail.length := by
  have lt := law.2.1 (12 : Fin 14) 13 (by decide)
  rw [endR,endL,List.length_append] at lt
  omega

private theorem newLawful {p : Prefix} {old tail : List Sound} (law : Lawful (complete p old))
    (positive : 0 < tail.length) : Lawful (complete p tail) := by
  refine ⟨?_,?_,rfl⟩
  · rw [← endEarly p old tail 0 (by decide)]
    exact law.1
  · intro i j ij
    have ie : i.val < 13 := by omega
    rw [← endEarly p old tail i ie]
    by_cases je : j.val < 13
    · rw [← endEarly p old tail j je]
      exact law.2.1 i j ij
    · have last : j = 13 := Fin.ext (by change j.val = 13; omega)
      have ib := endBound law i ie
      rw [endR] at ib
      rw [last,endL,List.length_append]
      omega

private theorem earlyRow {p : Prefix} {old tail : List Sound} {n : Spelling} {row : Sound → Prop}
    (all : CompleteWord p.word) (law : Lawful (complete p old)) (before : (slot n).val < 13)
    (ok : RowOK (complete p old) n row) : RowOK (complete p tail) n row := by
  have bound := endBound law (slot n) before
  rw [endR] at bound
  have en := endEarly p old tail (slot n) before
  have so := startInfo all n old
  have sn := startInfo all n tail
  have wordAt (w : List Sound) : (complete p w).word[prefixStart p n]? = p.word[prefixStart p n]? :=
    List.getElem?_append_left so.2
  have first := ok.2.2.1
  rw [so.1,wordAt] at first
  have size := ok.1
  rw [so.1] at size
  refine ⟨by rwa [sn.1,← en],?_,by rwa [sn.1,wordAt],?_⟩
  · rw [← en]
    change _ ≤ (p.word ++ tail).length
    rw [List.length_append]
    omega
  · have same : block (complete p tail) n = block (complete p old) n := by
      unfold block
      rw [sn.1,so.1,← en]
      change ((p.word ++ tail).take _).drop _ = ((p.word ++ old).take _).drop _
      rw [List.take_append_of_le_length bound,List.take_append_of_le_length bound]
    rw [same]
    exact ok.2.2.2

private theorem occAppend (p t : List Sound) :
    hOccurrences (p ++ t) = hOccurrences p + hOccurrences t := by
  simp [hOccurrences,List.filter_append]

private theorem occPos {w : List Sound} (member : Sound.h ∈ w) : 0 < hOccurrences w :=
  List.length_pos_of_mem (List.mem_filter.mpr ⟨member,rfl⟩)

private theorem occZero {w : List Sound} (none : Sound.h ∉ w) : hOccurrences w = 0 := by
  unfold hOccurrences
  rw [List.filter_eq_nil_iff.mpr ?_]
  · rfl
  · intro s hs
    cases s <;> first | decide | exact (none hs).elim

private theorem oneInPrefix {p : Prefix} {old : List Sound} {fig : Bool}
    (fit : Fits (complete p old) (names fig) (matrix fig) damaged) :
    hOccurrences p.word = 1 ∧ Sound.h ∉ old := by
  have hp := occPos (prefixComplete fit Sound.h)
  have one := fit.2.2.1
  change hOccurrences (p.word ++ old) = 1 at one
  rw [occAppend] at one
  refine ⟨by omega,?_⟩
  intro bad
  have pos := occPos bad
  omega

private theorem necessity {p : Prefix} {tail : List Sound} {fig : Bool}
    (fit : Fits (complete p tail) (names fig) (matrix fig) damaged) :
    tail ≠ [] ∧ ∀ s ∈ tail, s ∈ eligibleFinals := by
  have positive := tailPositive fit.1
  refine ⟨fun e => by simp [e] at positive,?_⟩
  intro s hs
  have ha := core fit .haL (by decide)
  have blockH := finalBlock (n := sourceName .haL) (prefixComplete fit) (by rfl) tail
  apply (finals.2.2.1 s).mpr
  refine ⟨(ha.2.2.2 s).mpr ?_,?_⟩
  · rw [blockH]
    exact List.mem_append_right _ hs
  · rintro rfl
    exact (oneInPrefix fit).2 hs

private theorem finalRow {p : Prefix} {old tail : List Sound} {fig : Bool}
    (fit : Fits (complete p old) (names fig) (matrix fig) damaged)
    (allowed : ∀ s ∈ tail, s ∈ eligibleFinals) (k : Key) (hk : k ∈ [Key.aL,.haL]) :
    RowOK (complete p tail) (names fig k) (matrix fig k) := by
  have all := prefixComplete fit
  have same : names fig k = sourceName k ∧ ∀ s, matrix fig k s ↔ Edition.editorial k s := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl <;> cases fig <;> exact ⟨rfl,fun _ => Iff.rfl⟩
  have last : slot (sourceName k) = 13 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl <;> rfl
  have oldRow := core fit k (by simp_all)
  have sn := startInfo all (sourceName k) tail
  have so := startInfo all (sourceName k) old
  have atStart := oldRow.2.2.1
  rw [so.1] at atStart
  change (p.word ++ old)[prefixStart p (sourceName k)]? = some _ at atStart
  rw [List.getElem?_append_left so.2] at atStart
  rw [same.1]
  refine ⟨?_,?_,?_,?_⟩
  · rw [sn.1,last,endL,List.length_append]
    omega
  · rw [last,endL]
    exact Nat.le_refl _
  · rw [sn.1]
    change (p.word ++ tail)[_]? = _
    rwa [List.getElem?_append_left sn.2]
  · intro s
    have support := saturated fit k hk s
    rw [so.1,endR] at support
    change Edition.editorial k s ↔ s ∈ ((p.word ++ old).take p.word.length).drop _ at support
    rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length] at support
    rw [finalBlock all last tail,List.mem_append,same.2 s]
    constructor
    · exact fun hs => Or.inl (support.mp hs)
    · rintro (x | x)
      · exact support.mpr x
      · have sem := (finals.2.2.1 s).mp (allowed s x)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
        rcases hk with rfl | rfl
        · exact (by decide : ∀ z, Edition.editorial .aL z) s
        · exact sem.1

private theorem replaceTail {p : Prefix} {old tail : List Sound} {fig : Bool}
    (fit : Fits (complete p old) (names fig) (matrix fig) damaged)
    (nonempty : tail ≠ []) (allowed : ∀ s ∈ tail, s ∈ eligibleFinals) :
    Fits (complete p tail) (names fig) (matrix fig) damaged := by
  have positive : 0 < tail.length := by
    cases tail <;> simp_all
  have hp := prefixComplete fit
  refine ⟨newLawful fit.1 positive,fun s => List.mem_append_left _ (hp s),?_,?_⟩
  · change hOccurrences (p.word ++ tail) = 1
    have none : Sound.h ∉ tail := fun h => ((finals.2.2.1 .h).mp (allowed _ h)).2 rfl
    rw [occAppend,(oneInPrefix fit).1,occZero none]
  · intro k kept
    by_cases special : k ∈ [Key.aL,.haL]
    · exact finalRow fit allowed k special
    · have before : (slot (names fig k)).val < 13 := by
        cases fig <;> cases k <;> first | decide | exact (kept (by decide)).elim | exact (special (by decide)).elim
      exact earlyRow hp fit.1 before (fit.2.2.2 k kept)

private theorem result (fig : Bool) : PrefixClaim (names fig) (matrix fig) := by
  intro p permitted tail
  obtain ⟨old,fit⟩ := permitted
  rw [optimal]
  constructor
  · exact necessity
  · rintro ⟨nonempty,allowed⟩
    exact replaceTail ((optimal _ _).mp fit) nonempty allowed

theorem source : PrefixClaim sourceName Edition.editorial := result false
theorem figure : PrefixClaim figureName Edition.printed := result true

/-- At total length 43, every fitting completion has 42 prefix positions and
exactly one final sound. Combined with the classification, each of the 32
eligible singleton endings works for every such prefix. -/
def MinimumLengthClaim (n : Key → Spelling) (m : Matrix) : Prop :=
  ∀ (p : Prefix) (tail : List Sound), Admits (complete p tail) n m →
    (complete p tail).word.length = 43 → p.word.length = 42 ∧ tail.length = 1

private theorem minimumResult (fig : Bool) : MinimumLengthClaim (names fig) (matrix fig) := by
  intro p tail ok length
  have fit := (optimal _ _).mp ok
  have all := prefixComplete fit
  have count := Edition.requiredLength soundTypes p.word (by decide) (fun x _ => all x)
  change 42 ≤ p.word.length at count
  have positive := tailPositive fit.1
  change (p.word ++ tail).length = 43 at length
  rw [List.length_append] at length
  exact ⟨by omega,by omega⟩

theorem sourceMinimumLength : MinimumLengthClaim sourceName Edition.editorial := minimumResult false
theorem figureMinimumLength : MinimumLengthClaim figureName Edition.printed := minimumResult true


/-- For a prefix which admits a completion of total length 43, the complete
set of endings at that same length consists of the 32 eligible singletons. -/
def MinimumEndingsClaim (n : Key → Spelling) (m : Matrix) : Prop :=
  ∀ p : Prefix, (∃ t, Admits (complete p t) n m ∧ (complete p t).word.length = 43) →
    ∀ t, (Admits (complete p t) n m ∧ (complete p t).word.length = 43) ↔
      ∃ s ∈ eligibleFinals, t = [s]

private theorem minimumEndings (fig : Bool) : MinimumEndingsClaim (names fig) (matrix fig) := by
  intro p given tail
  obtain ⟨old,fit,sz⟩ := given
  have len := (minimumResult fig p old fit sz).1
  have cls := result fig p ⟨old,fit⟩
  constructor
  · rintro ⟨ok,sz'⟩
    have one := (minimumResult fig p tail ok sz').2
    cases tail with
    | nil => contradiction
    | cons s rest =>
      have zero : rest.length = 0 := by simpa using one
      have empty := List.eq_nil_of_length_eq_zero zero
      subst rest
      exact ⟨s,((cls _).mp ok).2 _ (by simp),rfl⟩
  · rintro ⟨s,hs,rfl⟩
    refine ⟨(cls _).mpr ⟨by simp,?_⟩,?_⟩
    · intro x hx
      simpa [List.mem_singleton.mp hx] using hs
    · change (p.word ++ [s]).length = 43
      simp [len]

theorem sourceMinimumEndings : MinimumEndingsClaim sourceName Edition.editorial := minimumEndings false
theorem figureMinimumEndings : MinimumEndingsClaim figureName Edition.printed := minimumEndings true

#print axioms source
#print axioms figure
#print axioms sourceMinimumLength
#print axioms figureMinimumLength
#print axioms sourceMinimumEndings
#print axioms figureMinimumEndings
end Panini.Project3.AllMarkers.ArbitraryPrefix
