import DoctoralMarkerReadback
import NamedMarker
import StockBase

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 48000000
set_option maxRecDepth 16000
namespace Panini.Project3.AllMarkers
open Edition

theorem RowOK.toEndsAt {l : Layout} {n : Spelling} {p : Sound → Prop} (h : RowOK l n p) :
    EndsAt l.word n.initial p (l.finish (slot n)) := by
  obtain ⟨lt,bound,first,cells⟩ := h
  refine ⟨start l n, lt, bound, first, ?_⟩
  intro s
  rw [cells s]
  constructor
  · intro hm
    obtain ⟨j,e⟩ := List.mem_iff_getElem?.mp hm
    unfold block at e
    rw [List.getElem?_drop, List.getElem?_take] at e
    split at e
    · rename_i hh
      exact ⟨start l n + j, by omega, hh, e⟩
    · contradiction
  · rintro ⟨i,above,below,atS⟩
    refine List.mem_iff_getElem?.mpr ⟨i - start l n, ?_⟩
    unfold block
    simpa [List.getElem?_drop, Nat.add_sub_of_le above, List.getElem?_take, below] using atS

theorem RowOK.toNamed {l : Layout} {n : Spelling} {p : Sound → Prop} (h : RowOK l n p) :
    StartsWithRealization l.word n.initial p := by
  obtain ⟨lt,_,first,cells⟩ := h
  let hi := l.finish (slot n)
  let lo := start l n
  have hh : (block l n).head? = some n.initial := by
    unfold block
    simpa [List.head?_drop, List.getElem?_take, lt] using first
  have split : l.word = ((l.word.take hi).take lo ++ block l n) ++ l.word.drop hi := by
    unfold block
    rw [List.take_append_drop, List.take_append_drop]
  cases shape : block l n with
  | nil => simp [shape] at hh
  | cons firstSound tail =>
    have eq : firstSound = n.initial := by simpa [shape] using hh
    subst firstSound
    exact ⟨_, tail, _, by simpa [shape, List.append_assoc] using split,
      by intro s; simpa [shape] using (cells s).symm⟩

def criticalRows : List Key :=
  [.aT, .aNSecond, .aM, .iN, .jhaL, .shaL, .raL, .vaL, .haSh, .haL]

private def lhs : List Key := [.aT,.aNSecond,.aM,.iN]
private def rhs : List Key := [.jhaL,.shaL]

private theorem noFour {xs : List Key} (small : xs.length ≤ 3) (a b c d : Key)
    (nd : [a,b,c,d].Nodup) (ha : a ∈ xs) (hb : b ∈ xs) (hc : c ∈ xs) (hd : d ∈ xs) :
    False := by
  have incl (k : Key) (hk : k ∈ [a,b,c,d]) : k ∈ xs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> assumption
  have z := requiredLength _ _ nd incl
  change 4 ≤ xs.length at z
  omega

theorem criticalLower {w : List Sound} {xs : List Key} {finish : Nat}
    (one : hOccurrences w = 1)
    (cover : ∀ k ∈ criticalRows, k ∉ xs → StartsWithRealization w (reading k).initial (editorial k))
    (ra : Key.raL ∉ xs → EndsAt w (reading .raL).initial (editorial .raL) finish)
    (ha : Key.haL ∉ xs → EndsAt w (reading .haL).initial (editorial .haL) finish) :
    4 ≤ xs.length := by
  by_cases small : xs.length ≤ 3
  · exfalso
    have edge (a b : Key) (pa : a ∈ lhs) (pb : b ∈ rhs) : a ∈ xs ∨ b ∈ xs := by
      by_cases ca : a ∈ xs
      · exact Or.inl ca
      by_cases cb : b ∈ xs
      · exact Or.inr cb
      exfalso
      have inL : ∀ x ∈ lhs, x ∈ criticalRows := by decide
      have inR : ∀ x ∈ rhs, x ∈ criticalRows := by decide
      have facts : ∀ x ∈ lhs, ∀ y ∈ rhs, editorial x .h ∧ editorial y .h ∧
          ¬ editorial x (reading y).initial ∧ ¬ editorial y (reading x).initial := by decide
      obtain ⟨ph,qh,exB,exA⟩ := facts _ pa _ pb
      exact NamedInitial.incompatibleStarts one (cover a (inL _ pa) ca)
        (cover b (inR _ pb) cb) ph qh exB exA
    have removedR (b : Key) (pb : b ∈ rhs) : b ∈ xs := by
      by_cases hb : b ∈ xs
      · exact hb
      · have left (a : Key) (p : a ∈ lhs) : a ∈ xs := (edge a b p pb).resolve_right hb
        exact (noFour small .aT .aNSecond .aM .iN (by decide)
          (left _ (by decide)) (left _ (by decide)) (left _ (by decide)) (left _ (by decide))).elim
    have j := removedR .jhaL (by decide)
    have s := removedR .shaL (by decide)
    have rh : Key.haSh ∈ xs := by
      by_cases h : Key.haSh ∈ xs
      · exact h
      have hf := cover .haSh (by decide) h
      have f1 : Key.aT ∈ xs ∨ Key.raL ∈ xs := by
        by_cases a : Key.aT ∈ xs
        · exact Or.inl a
        by_cases b : Key.raL ∈ xs
        · exact Or.inr b
        exact (NamedInitial.trappedHubRow (s:=.dentalS) (insideSound:=.y) one
          (cover _ (by decide) a) (cover _ (by decide) b) hf
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).elim
      have f2 : Key.iN ∈ xs ∨ Key.vaL ∈ xs := by
        by_cases a : Key.iN ∈ xs
        · exact Or.inl a
        by_cases b : Key.vaL ∈ xs
        · exact Or.inr b
        exact (NamedInitial.trappedHubRow (s:=.dentalS) (insideSound:=.y) one
          (cover _ (by decide) a) (cover _ (by decide) b) hf
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)).elim
      rcases f1 with a | a <;> rcases f2 with b | b <;>
        exact (noFour small _ _ _ _ (by decide) j s a b).elim
    have k1 : Key.raL ∉ xs := fun hh => noFour small _ _ _ _ (by decide) j s rh hh
    have k2 : Key.haL ∉ xs := fun hh => noFour small _ _ _ _ (by decide) j s rh hh
    exact (by decide : ¬ editorial .raL .y)
      (NamedMarker.sharedEndpointForcesInclusion one (ra k1) (ha k2) (by decide) .y (by decide))
  · omega

theorem printedCritical : ∀ k ∈ criticalRows, ∀ s, printed k s ↔ editorial k s := by decide

theorem criticalFromFits {l : Layout} {names : Key → Spelling} {m : Matrix} {xs t : List Key}
    (fit : Fits l names m xs)
    (agree : ∀ k ∈ criticalRows, names k = sourceName k ∧ ∀ s, m k s ↔ editorial k s)
    (keep : ∀ k ∈ criticalRows, k ∉ t → k ∉ xs) : 4 ≤ t.length := by
  have row (k : Key) (inside : k ∈ criticalRows) (ok : k ∉ t) :
      RowOK l (sourceName k) (editorial k) := by
    obtain ⟨name,cells⟩ := agree k inside
    have h := fit.2.2.2 k (keep k inside ok)
    rw [name] at h
    exact ⟨h.1,h.2.1,h.2.2.1,fun s => (cells s).symm.trans (h.2.2.2 s)⟩
  exact criticalLower fit.2.2.1 (fun k p h => (row k p h).toNamed)
    (fun h => (row .raL (by decide) h).toEndsAt)
    (fun h => (row .haL (by decide) h).toEndsAt)

theorem editorial : SourceMinimumClaim :=
  ⟨fun _ _ h => criticalFromFits h (fun _ _ => ⟨rfl,fun _ => Iff.rfl⟩) (fun _ _ t => t),
   sourceWitness, by decide, sourceLoss⟩

theorem printed : LiteralMinimumClaim := by
  refine ⟨?_, figureWitness, by decide, figureLoss⟩
  intro l xs fit
  apply criticalFromFits fit _ (fun _ _ h => h)
  intro k inside
  refine ⟨?_, printedCritical k inside⟩
  cases k <;> first | rfl | exact (by decide : ¬ _ ) inside | contradiction

end Panini.Project3.AllMarkers
