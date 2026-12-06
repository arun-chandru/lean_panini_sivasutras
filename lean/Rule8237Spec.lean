import Edition

/-! A.8.2.37. The local input to the rule has already been identified as a
root portion. The future frame starts after guṇa and suffix/ending selection.
The two selection conventions for a counterfactual table are explicit. -/
set_option autoImplicit false
namespace Panini.Project3.Rule8237
open Edition

inductive Place where | labial | velar | retroflex | dental | palatal
  deriving DecidableEq

/-- Restrict place comparisons to oral stops. This excludes homorganic
    sibilants from a stop-to-stop application of *khari ca*. -/
def stopPlace : Sound → Option Place
  | .p | .ph | .b | .bh => some .labial
  | .k | .kh | .g | .gh => some .velar
  | .retT | .retTh | .retD | .retDh => some .retroflex
  | .t | .th | .d | .dh => some .dental
  | .c | .ch | .j | .jh => some .palatal
  | _ => none

def sameStopPlace (x out : Sound) : Prop :=
  stopPlace x ≠ none ∧ stopPlace x = stopPlace out

/-- The expected aspirated mates of the four baŚ inputs. Used in statements,
    independently of the candidate relation, which reads both edition rows. -/
def aspirate : Sound → Sound
  | .b => .bh | .g => .gh | .retD => .retDh | .d => .dh | x => x

def Candidate (m : Matrix) (x out : Sound) : Prop :=
  m .baSh x ∧ m .row28 out ∧ sameStopPlace x out

inductive Policy where | placeOnly | identityFirst | requireChange

def Selected (m : Matrix) (p : Policy) (x out : Sound) : Prop :=
  Candidate m x out ∧ match p with
    | .placeOnly => True
    | .identityFirst => Candidate m x x → out = x
    | .requireChange => out ≠ x

inductive Following where | s | dhv | padaEnd | other

def licensedFollowing : Following → Bool
  | .s | .dhv | .padaEnd => true
  | .other => false

structure Window where
  inDhatu : Bool
  before : List Sound
  site : Sound
  after : List Sound
  following : Following

def rootPart (w : Window) : List Sound := w.before ++ w.site :: w.after

def vowelFlag (s : Sound) : Bool :=
  match bandOf s with | .vowel => true | _ => false

def endsInJhash (xs : List Sound) : Prop :=
  match xs.getLast? with
  | none => False
  | some x => editorial .jhaRetroS x

/-- baŚ inside the selected one-vowel, jhaṢ-final root portion. -/
def Enabled (w : Window) : Prop :=
  w.inDhatu = true ∧ licensedFollowing w.following = true ∧
  (rootPart w).countP vowelFlag = 1 ∧ endsInJhash (rootPart w) ∧
  editorial .baSh w.site

def Step (m : Matrix) (p : Policy) (w : Window) (out : Sound) : Prop :=
  (Enabled w ∧ Selected m p w.site out) ∨ (¬ Enabled w ∧ out = w.site)

/-- Stop-to-stop portion of A.8.4.55 on the audited source classes. -/
def KharStopStep (x following out : Sound) : Prop :=
  editorial .jhaL x ∧ editorial .khaR following ∧
  editorial .caR out ∧ sameStopPlace x out

def budh (following : Following) : Window := ⟨true, [], .b, [.o, .dh], following⟩

def futureForm (onset : Sound) : List Sound :=
  [onset, .o, .t, .dentalS, .y, .a, .n, .t, .e]

/-- Kāśikā's plural. Root, guṇa and the future ending are supplied.
    The initial substitute and the pre-sibilant dental are inferred. -/
def BudhFuture (m : Matrix) (p : Policy) (surface : List Sound) : Prop :=
  ∃ first dental : Sound,
    Step m p (budh .s) first ∧ KharStopStep .dh .dentalS dental ∧
    surface = [first, .o, dental, .dentalS, .y, .a, .n, .t, .e]

def CandidateClaim : Prop :=
  (∀ x out, Candidate editorial x out ↔ editorial .baSh x ∧ out = aspirate x) ∧
  (∀ x out, Candidate printed x out ↔ editorial .baSh x ∧ (out = aspirate x ∨ out = x))

/-- Complete comparison over all windows, including inactive ones. -/
def WindowClaim : Prop :=
  (∀ p w out, Step editorial p w out ↔
    (Enabled w ∧ out = aspirate w.site) ∨ (¬ Enabled w ∧ out = w.site)) ∧
  (∀ w out, Step printed .requireChange w out ↔ Step editorial .requireChange w out) ∧
  (∀ w out, Step printed .identityFirst w out ↔ out = w.site) ∧
  (∀ w out, Step printed .placeOnly w out ↔
    out = w.site ∨ (Enabled w ∧ out = aspirate w.site))

def FutureClaim : Prop :=
  (∀ p w, BudhFuture editorial p w ↔ w = futureForm .bh) ∧
  (∀ w, BudhFuture printed .requireChange w ↔ w = futureForm .bh) ∧
  (∀ w, BudhFuture printed .identityFirst w ↔ w = futureForm .b) ∧
  (∀ w, BudhFuture printed .placeOnly w ↔ w = futureForm .bh ∨ w = futureForm .b) ∧
  futureForm .bh ≠ futureForm .b

/-- The Kāśikā's boddhā exclusion: before the t-initial suffix there is no
    activation here. Its other operations are outside this test. -/
def ControlClaim : Prop :=
  Enabled (budh .s) ∧ ¬ Enabled (budh .other) ∧
  (∀ p out, Step editorial p (budh .other) out ↔ out = .b) ∧
  (∀ p out, Step printed p (budh .other) out ↔ out = .b)

def RuleClaim : Prop := CandidateClaim ∧ WindowClaim ∧ FutureClaim ∧ ControlClaim

end Panini.Project3.Rule8237
