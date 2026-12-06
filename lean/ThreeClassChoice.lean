import ThreeClassChoiceSpec
import ThreeClassProof

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2000000
namespace Panini.Project3.ThreeClass
open SanskritBridge

deriving instance DecidableEq for Five

private inductive Case where | c0 | c1 | c2 | c3 | c4 | c5 | c6 | c7 | c8

private def retained : Case → List Five
  | .c0 => [.aM,.shaL,.aSh]
  | .c1 => [.aM,.shaL,.jhaL]
  | .c2 => [.aM,.shaL,.yaY]
  | .c3 => [.aM,.aSh,.jhaL]
  | .c4 => [.aM,.aSh,.yaY]
  | .c5 => [.aM,.jhaL,.yaY]
  | .c6 => [.shaL,.aSh,.jhaL]
  | .c7 => [.shaL,.aSh,.yaY]
  | .c8 => [.shaL,.jhaL,.yaY]

private def layout : Case → List Band
  | .c0 => [.voiced,.vowel,.semiNasal,.hub,.sibilant,.voiceless]
  | .c1 => [.vowel,.semiNasal,.hub,.sibilant,.voiced,.voiceless]
  | .c2 => [.voiced,.voiceless,.semiNasal,.vowel,.hub,.sibilant]
  | .c3 => [.vowel,.semiNasal,.hub,.voiced,.voiceless,.sibilant]
  | .c4 => [.vowel,.hub,.semiNasal,.voiced,.voiceless,.sibilant]
  | .c5 => [.vowel,.semiNasal,.hub,.sibilant,.voiced,.voiceless,.semiNasal]
  | .c6 => [.vowel,.semiNasal,.voiced,.hub,.sibilant,.voiceless]
  | .c7 => [.voiceless,.semiNasal,.voiced,.vowel,.hub,.sibilant]
  | .c8 => [.vowel,.hub,.sibilant,.voiced,.voiceless,.semiNasal]

/-- Zero-based group offsets and widths. An unused row has no witness. -/
private def span : Case → Five → Nat × Nat
  | .c0, .aM => (1,3)
  | .c0, .shaL => (3,2)
  | .c0, .aSh => (0,4)
  | .c1, .aM => (0,3)
  | .c1, .shaL => (2,2)
  | .c1, .jhaL => (2,4)
  | .c2, .aM => (2,3)
  | .c2, .shaL => (4,2)
  | .c2, .yaY => (0,3)
  | .c3, .aM => (0,3)
  | .c3, .aSh => (0,4)
  | .c3, .jhaL => (2,4)
  | .c4, .aM => (0,3)
  | .c4, .aSh => (0,4)
  | .c4, .yaY => (2,3)
  | .c5, .aM => (0,3)
  | .c5, .jhaL => (2,4)
  | .c5, .yaY => (4,3)
  | .c6, .shaL => (3,2)
  | .c6, .aSh => (0,4)
  | .c6, .jhaL => (2,4)
  | .c7, .shaL => (4,2)
  | .c7, .aSh => (1,4)
  | .c7, .yaY => (0,3)
  | .c8, .shaL => (1,2)
  | .c8, .jhaL => (1,4)
  | .c8, .yaY => (3,3)
  | _, _ => (0,0)

private def bit : Five → Nat
  | .aM => 1
  | .shaL => 2
  | .aSh => 4
  | .jhaL => 8
  | .yaY => 16

private def choose (a b c : Five) : Case :=
  match bit a + bit b + bit c with
  | 7 => .c0
  | 11 => .c1
  | 19 => .c2
  | 13 => .c3
  | 21 => .c4
  | 25 => .c5
  | 14 => .c6
  | 22 => .c7
  | 26 => .c8
  | _ => .c0

private def essential (f : Five) := f = .aSh ∨ f = .jhaL ∨ f = .yaY

private theorem classify (a b c : Five) :
    (a = b ∨ a = c ∨ b = c) ∨
    ((essential a ∧ essential b ∧ essential c) ∧
      Chosen a b c .aSh ∧ Chosen a b c .jhaL ∧ Chosen a b c .yaY) ∨
    (a ∈ retained (choose a b c) ∧ b ∈ retained (choose a b c) ∧ c ∈ retained (choose a b c)) := by
  unfold essential Chosen
  cases a <;> cases b <;> cases c <;> decide

private def sounds (g : List Band) : List Sound := g.flatMap inventory

private theorem inventoryMember (s : Sound) (g : Band) : s ∈ inventory g ↔ bandOf s = g := by
  cases s <;> cases g <;> decide

private theorem memSounds (s : Sound) (groups : List Band) :
    s ∈ sounds groups ↔ bandOf s ∈ groups := by
  simp only [sounds,List.mem_flatMap,inventoryMember]
  constructor
  · rintro ⟨g,mem,e⟩
    exact e.symm ▸ mem
  · intro h; exact ⟨_,h,rfl⟩

private theorem certificate {m : Matrix} (agree : FiveAgreement m) (card : Case) :
    let w := sounds (layout card)
    CompleteWord w ∧ hOccurrences w = 1 ∧ w.length < 61 ∧
    ∀ f ∈ retained card, Realizes w (m (fiveKey f)) := by
  dsimp only
  constructor
  · intro s
    apply (memSounds s _).mpr
    generalize bandOf s = g
    cases card <;> cases g <;> decide
  constructor
  · cases card <;> decide
  constructor
  · cases card <;> decide
  intro f hf
  let groups := layout card
  let pre := groups.take (span card f).1
  let mid := (groups.drop (span card f).1).take (span card f).2
  let post := (groups.drop (span card f).1).drop (span card f).2
  have shape (g : Band) : g ∈ mid ↔ g ∈ bands f := by
    change _ ↔ _
    revert hf
    cases card <;> cases f <;> cases g <;> decide
  have nonempty : ∃ s, m (fiveKey f) s := by
    cases f with
    | aM => exact ⟨.h,(agree _ _).mpr (by decide)⟩
    | shaL => exact ⟨.h,(agree _ _).mpr (by decide)⟩
    | aSh => exact ⟨.h,(agree _ _).mpr (by decide)⟩
    | jhaL => exact ⟨.h,(agree _ _).mpr (by decide)⟩
    | yaY => exact ⟨.y,(agree _ _).mpr (by decide)⟩
  have exactMem (s : Sound) : s ∈ sounds mid ↔ m (fiveKey f) s :=
    (memSounds s _).trans ((shape _).trans (agree _ _).symm)
  refine ⟨sounds pre,sounds mid,sounds post,?_,?_,exactMem⟩
  · have eq : pre ++ mid ++ post = groups := by
      dsimp [pre,mid,post]
      rw [List.append_assoc,List.take_append_drop,List.take_append_drop]
    simpa only [sounds,List.flatMap_append] using (congrArg sounds eq).symm
  · obtain ⟨s,hs⟩ := nonempty
    have hm := (exactMem s).mpr hs
    intro e
    simp [e] at hm

private theorem short {m : Matrix} (agree : FiveAgreement m) {a b c : Five}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (notCore : ¬ IsCore a b c) :
    ∃ w, ChoiceWord m a b c w ∧ hOccurrences w = 1 ∧ w.length < 61 := by
  rcases classify a b c with (h|h|h)|⟨⟨ha,hb,hc⟩,aa,aj,ay⟩|⟨ha,hb,hc⟩
  · exact False.elim (ab h)
  · exact False.elim (ac h)
  · exact False.elim (bc h)
  · exfalso
    apply notCore
    intro r
    constructor
    · rintro (rfl|rfl|rfl)
      · exact ha
      · exact hb
      · exact hc
    · rintro (rfl|rfl|rfl)
      · exact aa
      · exact aj
      · exact ay
  · obtain ⟨all,one,len,rows⟩ := certificate agree (choose a b c)
    refine ⟨_,⟨all,?_⟩,one,len⟩
    rintro r (rfl|rfl|rfl)
    · exact rows _ ha
    · exact rows _ hb
    · exact rows _ hc

private theorem coreWord {m : Matrix} {a b c : Five} (core : IsCore a b c) :
    ChoiceWord m a b c = Actual m := by
  funext w
  apply propext
  constructor
  · rintro ⟨all,real⟩
    refine ⟨all,?_⟩
    intro r
    apply real _ ((core _).mpr ?_)
    cases r <;> simp [five]
  · rintro ⟨all,real⟩
    refine ⟨all,?_⟩
    intro r sel
    rcases (core r).mp sel with rfl|rfl|rfl
    · exact real .aSh
    · exact real .jhaL
    · exact real .yaY

private theorem choice {m : Matrix} (agree : FiveAgreement m) (numeric : SanskritClaim m) :
    ChoiceClaim m := by
  intro a b c ab ac bc
  have less := short agree ab ac bc
  refine ⟨⟨?_,?_⟩,less⟩
  · intro optimum
    by_cases core : IsCore a b c
    · exact core
    · obtain ⟨w,ok,one,len⟩ := less core
      exact False.elim ((Nat.not_le_of_gt len) (optimum.2.2 w ⟨ok,one⟩))
  · intro core
    rw [coreWord (m:=m) core]
    exact numeric

theorem choiceEditorial : ChoiceClaim Edition.editorial := choice Edition.fiveEditorial editorial
theorem choicePrinted : ChoiceClaim Edition.printed := choice Edition.fivePrinted printed

end Panini.Project3.ThreeClass
