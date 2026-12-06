import EditionProofs

/-! Transport the weighted theorem to the 42 named sounds of both source editions.
    The maps below form a band-preserving bijection. Their pointwise extension
    preserves word length, individual multiplicities, and exact intervals. -/
set_option autoImplicit false
set_option warningAsError true
namespace Panini.Project3.SanskritBridge
open Panini.Project3

def inventory : Band → List Sound
  | .vowel => [.a, .i, .u, .vocalicR, .vocalicL, .e, .o, .ai, .au]
  | .hub => [.h]
  | .semiNasal => [.y, .v, .r, .l, .palN, .m, .velN, .retN, .n]
  | .voiced => [.jh, .bh, .gh, .retDh, .dh, .j, .b, .g, .retD, .d]
  | .voiceless => [.kh, .ph, .ch, .retTh, .th, .c, .retT, .t, .k, .p]
  | .sibilant => [.palS, .retS, .dentalS]

def sizes (group : Band) : Nat := (inventory group).length

def asLabel : Sound → Letter sizes
  | .a => ⟨.vowel, ⟨0, by decide⟩⟩
  | .i => ⟨.vowel, ⟨1, by decide⟩⟩
  | .u => ⟨.vowel, ⟨2, by decide⟩⟩
  | .vocalicR => ⟨.vowel, ⟨3, by decide⟩⟩
  | .vocalicL => ⟨.vowel, ⟨4, by decide⟩⟩
  | .e => ⟨.vowel, ⟨5, by decide⟩⟩
  | .o => ⟨.vowel, ⟨6, by decide⟩⟩
  | .ai => ⟨.vowel, ⟨7, by decide⟩⟩
  | .au => ⟨.vowel, ⟨8, by decide⟩⟩
  | .h => ⟨.hub, ⟨0, by decide⟩⟩
  | .y => ⟨.semiNasal, ⟨0, by decide⟩⟩
  | .v => ⟨.semiNasal, ⟨1, by decide⟩⟩
  | .r => ⟨.semiNasal, ⟨2, by decide⟩⟩
  | .l => ⟨.semiNasal, ⟨3, by decide⟩⟩
  | .palN => ⟨.semiNasal, ⟨4, by decide⟩⟩
  | .m => ⟨.semiNasal, ⟨5, by decide⟩⟩
  | .velN => ⟨.semiNasal, ⟨6, by decide⟩⟩
  | .retN => ⟨.semiNasal, ⟨7, by decide⟩⟩
  | .n => ⟨.semiNasal, ⟨8, by decide⟩⟩
  | .jh => ⟨.voiced, ⟨0, by decide⟩⟩
  | .bh => ⟨.voiced, ⟨1, by decide⟩⟩
  | .gh => ⟨.voiced, ⟨2, by decide⟩⟩
  | .retDh => ⟨.voiced, ⟨3, by decide⟩⟩
  | .dh => ⟨.voiced, ⟨4, by decide⟩⟩
  | .j => ⟨.voiced, ⟨5, by decide⟩⟩
  | .b => ⟨.voiced, ⟨6, by decide⟩⟩
  | .g => ⟨.voiced, ⟨7, by decide⟩⟩
  | .retD => ⟨.voiced, ⟨8, by decide⟩⟩
  | .d => ⟨.voiced, ⟨9, by decide⟩⟩
  | .kh => ⟨.voiceless, ⟨0, by decide⟩⟩
  | .ph => ⟨.voiceless, ⟨1, by decide⟩⟩
  | .ch => ⟨.voiceless, ⟨2, by decide⟩⟩
  | .retTh => ⟨.voiceless, ⟨3, by decide⟩⟩
  | .th => ⟨.voiceless, ⟨4, by decide⟩⟩
  | .c => ⟨.voiceless, ⟨5, by decide⟩⟩
  | .retT => ⟨.voiceless, ⟨6, by decide⟩⟩
  | .t => ⟨.voiceless, ⟨7, by decide⟩⟩
  | .k => ⟨.voiceless, ⟨8, by decide⟩⟩
  | .p => ⟨.voiceless, ⟨9, by decide⟩⟩
  | .palS => ⟨.sibilant, ⟨0, by decide⟩⟩
  | .retS => ⟨.sibilant, ⟨1, by decide⟩⟩
  | .dentalS => ⟨.sibilant, ⟨2, by decide⟩⟩

def asSound : Letter sizes → Sound
  | ⟨group, index⟩ => (inventory group).get index

theorem sound_inverse (s : Sound) : asSound (asLabel s) = s := by cases s <;> decide

theorem label_inverse (label : Letter sizes) : asLabel (asSound label) = label := by
  rcases label with ⟨g, i⟩
  cases g <;> (revert i; decide)

theorem group_asLabel (s : Sound) : (asLabel s).1 = bandOf s := by cases s <;> rfl

theorem group_asSound (label : Letter sizes) : bandOf (asSound label) = label.1 := by
  rw [← group_asLabel, label_inverse]

theorem multiplicity (s : Sound) (w : List Sound) :
    (w.map asLabel).count (asLabel s) = w.count s := by
  induction w with
  | nil => rfl
  | cons head tail ih =>
    by_cases same : head = s
    · subst head
      simp [ih]
    · have diff : asLabel head ≠ asLabel s := fun eq => same (by simpa [sound_inverse] using congrArg asSound eq)
      simp [ih, same, diff]

private theorem mapComplete {α β : Type} {w : List α} {convert : α → β}
    (onto : ∀ b, ∃ a, convert a = b) (h : CompleteWord w) : CompleteWord (w.map convert) := by
  intro b
  obtain ⟨a, rfl⟩ := onto b
  exact List.mem_map.mpr ⟨a,h a,rfl⟩

private theorem mapRealizes {α β : Type} {w : List α} {convert : α → β}
    {before : α → Prop} {after : β → Prop} (onto : ∀ b, ∃ a, convert a = b)
    (agreement : ∀ a, before a ↔ after (convert a)) (h : Realizes w before) :
    Realizes (w.map convert) after := by
  rcases h with ⟨left,block,right,rfl,positive,decode⟩
  refine ⟨left.map convert,block.map convert,right.map convert,by simp,?_,?_⟩
  · simpa using positive
  · intro b
    constructor
    · intro inside
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp inside
      exact (agreement a).mp ((decode a).mp ha)
    · intro value
      obtain ⟨a,rfl⟩ := onto b
      exact List.mem_map.mpr ⟨a, (decode a).mpr ((agreement a).mpr value), rfl⟩

private def actual (m : Matrix) (w : List Sound) : Prop :=
  CompleteWord w ∧ ∀ f : Five, Realizes w (m (fiveKey f))

private theorem toFive {m : Matrix} (agree : FiveAgreement m) {w : List Sound}
    (ok : actual m w) : FiveWord sizes (w.map asLabel) := by
  have onto (b : Letter sizes) : ∃ sound, asLabel sound = b := ⟨asSound b, label_inverse b⟩
  refine ⟨mapComplete onto ok.1, ?_⟩
  intro f
  apply mapRealizes onto _ (ok.2 f)
  intro s
  simpa only [group_asLabel] using agree f s

private theorem toActual {m : Matrix} (agree : FiveAgreement m) {w : List (Letter sizes)}
    (ok : FiveWord sizes w) : actual m (w.map asSound) := by
  have onto (s : Sound) : ∃ label, asSound label = s := ⟨asLabel s, sound_inverse s⟩
  refine ⟨mapComplete onto ok.1, ?_⟩
  intro f
  apply mapRealizes onto _ (ok.2 f)
  intro label
  simpa only [group_asSound] using (agree f (asSound label)).symm

private theorem filterMapLength {α β : Type} (convert : α → β) (old : α → Bool)
    (new : β → Bool) (onLabels : ∀ a, new (convert a) = old a) (w : List α) :
    ((w.map convert).filter new).length = (w.filter old).length := by
  induction w with
  | nil => rfl
  | cons head tail ih =>
    cases e : old head <;> simp [onLabels, e, ih]

private def isH : Sound → Bool | .h => true | _ => false

theorem one_label (w : List Sound) : OneHub (w.map asLabel) ↔ hOccurrences w = 1 := by
  unfold OneHub
  change ((w.map asLabel).filter _).length = 1 ↔ (w.filter isH).length = 1
  rw [filterMapLength asLabel isH _ (by intro s; cases s <;> rfl)]

theorem one_sound (w : List (Letter sizes)) : hOccurrences (w.map asSound) = 1 ↔ OneHub w := by
  unfold OneHub
  change ((w.map asSound).filter isH).length = 1 ↔ (w.filter _).length = 1
  rw [filterMapLength asSound (fun x => decide (x.1 = .hub)) isH]
  intro label
  rw [← label_inverse label]
  generalize asSound label = s
  rw [sound_inverse]
  cases s <;> rfl

private theorem transferMinimum {α β : Type} {fromA : α → β} {fromB : β → α}
    {left : List α → Prop} {right : List β → Prop} {n : Nat}
    (forward : ∀ w, left w → right (w.map fromA))
    (backward : ∀ w, right w → left (w.map fromB)) (minimum : MinimumLength right n) :
    MinimumLength left n := by
  obtain ⟨⟨w, valid, cost⟩, lower⟩ := minimum
  refine ⟨⟨w.map fromB, backward w valid, by simpa using cost⟩, ?_⟩
  intro word hw
  simpa using lower (word.map fromA) (forward word hw)

/-- All word lengths are over named base sound types, including multiplicities. -/
theorem fromWeighted {m : Matrix} (agree : FiveAgreement m) (weighted : WeightedClaim) :
    SanskritFiveClaim m := by
  have both := weighted sizes (by intro g; cases g <;> decide) rfl
  change MinimumLength (FiveWord sizes) 43 ∧
    MinimumLength (fun w => FiveWord sizes w ∧ OneHub w) 61 at both
  change MinimumLength (actual m) 43 ∧
    MinimumLength (fun w => actual m w ∧ hOccurrences w = 1) 61
  constructor
  · exact transferMinimum (fun _ => toFive agree) (fun _ => toActual agree) both.1
  · apply transferMinimum (fromA := asLabel) (fromB := asSound) (right := fun w => FiveWord sizes w ∧ OneHub w) _ _ both.2
    · intro w h
      exact ⟨toFive agree h.1, (one_label w).mpr h.2⟩
    · intro w h
      exact ⟨toActual agree h.1, (one_sound w).mpr h.2⟩

theorem editorialFive : WeightedClaim → SanskritFiveClaim Edition.editorial :=
  fromWeighted Edition.fiveEditorial

theorem printedFive : WeightedClaim → SanskritFiveClaim Edition.printed :=
  fromWeighted Edition.fivePrinted

end Panini.Project3.SanskritBridge
