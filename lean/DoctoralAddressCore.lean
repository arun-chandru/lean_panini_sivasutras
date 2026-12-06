import DoctoralAddressSpec
import StockBase

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace Panini.Project3.AllMarkers
open Edition

private theorem noBare (names : Key → Spelling) (m : Matrix)
    (same : Bare (names .aNFirst) = Bare (names .aNSecond))
    (narrow : ¬ m .aNFirst .h) (wide : m .aNSecond .h) :
    ¬ ∃ decode : Sound × Marker → Sound → Prop, ∀ k s, decode (Bare (names k)) s ↔ m k s := by
  rintro ⟨decode, h⟩
  apply narrow
  apply (h .aNFirst .h).mp
  rw [same]
  exact (h .aNSecond .h).mpr wide

theorem sourceAddresses : AddressClaim sourceName editorial := by
  refine ⟨?_, ?_, noBare _ _ rfl (by decide) (by decide)⟩
  · intro i; cases i <;> decide
  · intro i; cases i <;> decide

theorem figureAddresses : AddressClaim figureName printed := by
  refine ⟨?_, ?_, noBare _ _ rfl (by decide) (by decide)⟩
  · intro i; cases i <;> decide
  · intro i; cases i <;> decide

/-- Five independently retained opportunities suffice to force every sound to
appear before the R boundary even when four class requirements are omitted. -/
private def fiveKeys (s : Sound) : List Key :=
  (keys.filter (fun k => decide ((slot (sourceName k)).val ≤ 12 ∧
    (slot (figureName k)).val ≤ 12 ∧ editorial k s ∧ printed k s))).take 5

private theorem fiveCert (s : Sound) : (fiveKeys s).length = 5 ∧ (fiveKeys s).Nodup ∧
    ∀ k ∈ fiveKeys s, ((slot (sourceName k)).val ≤ 12 ∧ editorial k s) ∧
      ((slot (figureName k)).val ≤ 12 ∧ printed k s) := by cases s <;> decide

private theorem positions (names : Key → Spelling) (m : Matrix)
    (early : ∀ s k, k ∈ fiveKeys s → (slot (names k)).val ≤ 12 ∧ m k s)
    {l : Layout} {xs : List Key} (h : Fits l names m xs) (small : xs.length ≤ 4) :
    CompleteWord (l.word.take (l.finish 12)) := by
  intro s
  obtain ⟨five, distinct, _⟩ := fiveCert s
  have kept : ∃ k ∈ fiveKeys s, k ∉ xs := by
    apply Classical.byContradiction
    intro bad
    have allIn : ∀ k ∈ fiveKeys s, k ∈ xs := by
      intro k hk
      apply Classical.byContradiction
      intro absent
      exact bad ⟨k, hk, absent⟩
    have enough := Edition.requiredLength (fiveKeys s) xs distinct allIn
    omega
  obtain ⟨k,hk,notOmitted⟩ := kept
  obtain ⟨earlySlot, inside⟩ := early s k hk
  have ok := h.2.2.2 k notOmitted
  have inBlock := (ok.2.2.2 s).mp inside
  have hit : s ∈ l.word.take (l.finish (slot (names k))) := List.mem_of_mem_drop inBlock
  have upto : l.finish (slot (names k)) ≤ l.finish 12 := by
    by_cases identical : slot (names k) = 12
    · simp [identical]
    · have lt : (slot (names k)).val < (12 : Fin 14).val := by
        have diff : (slot (names k)).val ≠ 12 := fun eq => identical (Fin.ext eq)
        change (slot (names k)).val < 12
        omega
      exact Nat.le_of_lt (h.1.2.1 _ _ lt)
  exact (List.take_prefix_take_left upto).subset hit

private theorem hTagCount (w : List Sound) :
    (w.map soundId).count (soundId .h) = hOccurrences w := by
  induction w with
  | nil => rfl
  | cons x w ih => cases x <;> simp [hOccurrences,soundId] at ih ⊢ <;> omega

private theorem lengthLower (names : Key → Spelling) (m : Matrix)
    (early : ∀ s k, k ∈ fiveKeys s → (slot (names k)).val ≤ 12 ∧ m k s)
    {l : Layout} {xs : List Key} (h : Fits l names m xs) (small : xs.length ≤ 4) :
    CompleteWord (l.word.take (l.finish 12)) ∧ 43 ≤ l.word.length ∧
    ∃ x : Sound, x ≠ .h ∧ 2 ≤ ((l.word.map soundId).count (soundId x)) := by
  have complete := positions names m early h small
  have len := Edition.requiredLength soundTypes (l.word.take (l.finish 12))
    (by decide) (fun x _ => complete x)
  have base : soundTypes.length = 42 := by decide
  have nonempty := h.1.2.1 (12 : Fin 14) 13 (by decide)
  rw [h.1.2.2] at nonempty
  have size : (l.word.take (l.finish 12)).length = l.finish 12 := by
    simp [Nat.min_eq_left (Nat.le_of_lt nonempty)]
  have tail : (l.word.drop (l.finish 12)) ≠ [] := by
    intro eq
    have n := congrArg List.length eq
    simp only [List.length_drop,List.length_nil] at n
    omega
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ tail
  have left : 0 < ((l.word.take (l.finish 12)).map soundId).count (soundId x) :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨x, complete x, rfl⟩)
  have right : 0 < ((l.word.drop (l.finish 12)).map soundId).count (soundId x) :=
    List.count_pos_iff.mpr (List.mem_map.mpr ⟨x, hx, rfl⟩)
  have copies : 2 ≤ (l.word.map soundId).count (soundId x) := by
    rw [← List.take_append_drop (l.finish 12) l.word, List.map_append, List.count_append]
    omega
  refine ⟨complete, by omega, x, ?_, copies⟩
  rintro rfl
  rw [hTagCount, h.2.2.1] at copies
  omega

theorem sourceLengthLower {l : Layout} {xs : List Key} (h : Fits l sourceName editorial xs)
    (small : xs.length ≤ 4) :
    CompleteWord (l.word.take (l.finish 12)) ∧ 43 ≤ l.word.length ∧
    ∃ x : Sound, x ≠ .h ∧ 2 ≤ ((l.word.map soundId).count (soundId x)) :=
  lengthLower sourceName editorial (fun s k hk => ((fiveCert s).2.2 k hk).1) h small

theorem figureLengthLower {l : Layout} {xs : List Key} (h : Fits l figureName printed xs)
    (small : xs.length ≤ 4) :
    CompleteWord (l.word.take (l.finish 12)) ∧ 43 ≤ l.word.length ∧
    ∃ x : Sound, x ≠ .h ∧ 2 ≤ ((l.word.map soundId).count (soundId x)) :=
  lengthLower figureName printed (fun s k hk => ((fiveCert s).2.2 k hk).2) h small

end Panini.Project3.AllMarkers
