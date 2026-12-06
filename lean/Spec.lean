import Init

/-!
# A source-audited specification for the Śivasūtra study
This specification uses Lean 4.36.0 and its standard library. Names ending in
Claim or Agreement denote propositions. The inventory represents the base sound
types in this edition. Historical occurrence and row numbers are one-based.
-/

set_option autoImplicit false
set_option warningAsError true
namespace Panini.Project3

inductive Sound where
  | a | i | u | vocalicR | vocalicL | e | o | ai | au | h | y | v | r | l
  | palN | m | velN | retN | n | jh | bh | gh | retDh | dh | j | b | g | retD | d
  | kh | ph | ch | retTh | th | c | retT | t | k | p | palS | retS | dentalS

def hOccurrences (w : List Sound) : Nat :=
  (w.filter (fun x => match x with | .h => true | _ => false)).length

/-- A marker is not a sound in the interval it terminates. -/
inductive Marker where
  | retroN | k | velN | c | retroT | m | palN | retroS | palS | v | y | r | l

structure Line where
  sounds : List Sound
  marker : Marker

def historical : List Line := [
  ⟨[.a,.i,.u],.retroN⟩, ⟨[.vocalicR,.vocalicL],.k⟩,
  ⟨[.e,.o],.velN⟩, ⟨[.ai,.au],.c⟩,
  ⟨[.h,.y,.v,.r],.retroT⟩, ⟨[.l],.retroN⟩,
  ⟨[.palN,.m,.velN,.retN,.n],.m⟩, ⟨[.jh,.bh],.palN⟩,
  ⟨[.gh,.retDh,.dh],.retroS⟩, ⟨[.j,.b,.g,.retD,.d],.palS⟩,
  ⟨[.kh,.ph,.ch,.retTh,.th,.c,.retT,.t],.v⟩, ⟨[.k,.p],.y⟩,
  ⟨[.palS,.retS,.dentalS],.r⟩, ⟨[.h],.l⟩]

def throughLine (row : Nat) : List Sound :=
  ((historical.take row).map Line.sounds).flatten

def historicalWord : List Sound := throughLine historical.length

/-- Row identities in Petersen's regular matrix (Fig. 3.4).
    Row 18 and row 28 have edition-sensitive labels. -/
inductive Key where
  | aK | aC | aT | aNFirst | aNSecond | aM | aL | aSh | iK | iC | iN | uK
  | eNg | eC | aiC | khaY | khaR | row18 | caR | chaV | jaSh | jhaY
  | jhaR | jhaL | jhaSh | jhaRetroS | baSh | row28 | maY | yaPalN | yaN
  | yaM | yaY | yaR | raL | vaL | vaSh | shaR | shaL | haL | haSh

abbrev Matrix := Key → Sound → Prop

structure Reading where
  initial : Sound
  stop : Marker
  startPos : Nat
  endRow : Nat

/-- The occurrence reading for the source-based profile. The figure transcription
    is recorded separately in Edition.lean. -/
def reading : Key → Reading
  | .aK => ⟨.a,.k,1,2⟩ | .aC => ⟨.a,.c,1,4⟩ | .aT => ⟨.a,.retroT,1,5⟩
  | .aNFirst => ⟨.a,.retroN,1,1⟩ | .aNSecond => ⟨.a,.retroN,1,6⟩
  | .aM => ⟨.a,.m,1,7⟩ | .aL => ⟨.a,.l,1,14⟩ | .aSh => ⟨.a,.palS,1,10⟩
  | .iK => ⟨.i,.k,2,2⟩ | .iC => ⟨.i,.c,2,4⟩ | .iN => ⟨.i,.retroN,2,6⟩
  | .uK => ⟨.u,.k,3,2⟩ | .eNg => ⟨.e,.velN,6,3⟩ | .eC => ⟨.e,.c,6,4⟩
  | .aiC => ⟨.ai,.c,8,4⟩ | .khaY => ⟨.kh,.y,30,12⟩ | .khaR => ⟨.kh,.r,30,13⟩
  | .row18 => ⟨.velN,.m,17,7⟩ | .caR => ⟨.c,.r,35,13⟩ | .chaV => ⟨.ch,.v,32,11⟩
  | .jaSh => ⟨.j,.palS,25,10⟩ | .jhaY => ⟨.jh,.y,20,12⟩ | .jhaR => ⟨.jh,.r,20,13⟩
  | .jhaL => ⟨.jh,.l,20,14⟩ | .jhaSh => ⟨.jh,.palS,20,10⟩
  | .jhaRetroS => ⟨.jh,.retroS,20,9⟩ | .baSh => ⟨.b,.palS,26,10⟩
  | .row28 => ⟨.bh,.retroS,21,9⟩ | .maY => ⟨.m,.y,16,12⟩
  | .yaPalN => ⟨.y,.palN,11,8⟩ | .yaN => ⟨.y,.retroN,11,6⟩
  | .yaM => ⟨.y,.m,11,7⟩ | .yaY => ⟨.y,.y,11,12⟩ | .yaR => ⟨.y,.r,11,13⟩
  | .raL => ⟨.r,.l,13,14⟩ | .vaL => ⟨.v,.l,12,14⟩ | .vaSh => ⟨.v,.palS,12,10⟩
  | .shaR => ⟨.palS,.r,40,13⟩ | .shaL => ⟨.palS,.l,40,14⟩
  | .haL => ⟨.h,.l,10,14⟩ | .haSh => ⟨.h,.palS,10,10⟩

def Valid (q : Reading) : Prop :=
  0 < q.startPos ∧ 0 < q.endRow ∧
  (historical[q.endRow-1]?).map Line.marker = some q.stop ∧
  (throughLine q.endRow)[q.startPos-1]? = some q.initial

def decoded (k : Key) (s : Sound) : Prop :=
  let q := reading k
  Valid q ∧ s ∈ (throughLine q.endRow).drop (q.startPos-1)

def SourceAgreement (independent : Matrix) : Prop :=
  (∀ k, Valid (reading k)) ∧ (∀ k s, independent k s ↔ decoded k s)

def fiveExtra (s : Sound) : Prop := s ∈ [Sound.j,.b,.g,.retD,.d]

/-- Row 18 also requires a label entry in the concordance; its cells agree. -/
def FigureAgreement (printed editorial : Matrix) : Prop :=
  (∀ s, fiveExtra s → ¬ editorial .row28 s) ∧
  ∀ k s, printed k s ↔ editorial k s ∨ (k = .row28 ∧ fiveExtra s)

/-- A sound may occur several times in the block; no foreign sound is allowed. -/
def Realizes {α : Type} (w : List α) (target : α → Prop) : Prop :=
  ∃ left block right : List α, w = left ++ block ++ right ∧ block ≠ [] ∧
    ∀ x, x ∈ block ↔ target x

def CompleteWord {α : Type} (w : List α) : Prop := ∀ x : α, x ∈ w

def Covers (m : Matrix) (drop : Key → Prop) (w : List Sound) : Prop :=
  CompleteWord w ∧ ∀ k, ¬ drop k → Realizes w (m k)

def Feasible (m : Matrix) (drop : Key → Prop) : Prop :=
  ∃ w, Covers m drop w ∧ hOccurrences w = 1

def IsPair (a b i j : Key) : Prop := (a = i ∧ b = j) ∨ (a = j ∧ b = i)

def GoodPair (a b : Key) : Prop :=
  IsPair a b .aT .haSh ∨ IsPair a b .iN .haSh ∨ IsPair a b .jhaL .shaL

def RepairClaim (m : Matrix) : Prop :=
  ¬ Feasible m (fun _ => False) ∧
  (∀ i, ¬ Feasible m (fun k => k = i)) ∧
  ∀ a b, a ≠ b → (Feasible m (fun k => k = a ∨ k = b) ↔ GoodPair a b)

def MinimumLength {α : Type} (admissible : List α → Prop) (n : Nat) : Prop :=
  (∃ w, admissible w ∧ w.length = n) ∧ ∀ w, admissible w → n ≤ w.length

def StockClaim (m : Matrix) : Prop :=
  historicalWord.length = 43 ∧ hOccurrences historicalWord = 2 ∧
  Covers m (fun _ => False) historicalWord ∧ MinimumLength (Covers m (fun _ => False)) 43

/-- Fixed historical order only. 'allowed' marks exclusive right endpoints.
    A counterfactual interval can start at any position. -/
def FixedEnds (m : Matrix) (allowed : Nat → Prop) : Prop :=
  ∀ k, ∃ lo hi : Nat, lo < hi ∧ hi ≤ historicalWord.length ∧ allowed hi ∧
    ∀ s, m k s ↔ s ∈ (historicalWord.take hi).drop lo

def historicEnd (n : Nat) : Prop :=
  ∃ row, 0 < row ∧ row ≤ historical.length ∧ (throughLine row).length = n

def BoundariesClaim (m : Matrix) : Prop :=
  FixedEnds m historicEnd ∧ ∀ allowed, FixedEnds m allowed → ∀ n, historicEnd n → allowed n

inductive Band where | vowel | hub | semiNasal | voiced | voiceless | sibilant

deriving instance DecidableEq for Band

def bandOf : Sound → Band
  | .a | .i | .u | .vocalicR | .vocalicL | .e | .o | .ai | .au => .vowel
  | .h => .hub
  | .y | .v | .r | .l | .palN | .m | .velN | .retN | .n => .semiNasal
  | .jh | .bh | .gh | .retDh | .dh | .j | .b | .g | .retD | .d => .voiced
  | .kh | .ph | .ch | .retTh | .th | .c | .retT | .t | .k | .p => .voiceless
  | .palS | .retS | .dentalS => .sibilant

inductive Five where | aM | shaL | aSh | jhaL | yaY

def fiveKey : Five → Key
  | .aM => .aM | .shaL => .shaL | .aSh => .aSh | .jhaL => .jhaL | .yaY => .yaY

def bands : Five → List Band
  | .aM => [.vowel,.hub,.semiNasal]
  | .shaL => [.sibilant,.hub]
  | .aSh => [.vowel,.semiNasal,.voiced,.hub]
  | .jhaL => [.hub,.voiced,.voiceless,.sibilant]
  | .yaY => [.semiNasal,.voiced,.voiceless]

def FiveAgreement (m : Matrix) : Prop :=
  ∀ f s, m (fiveKey f) s ↔ bandOf s ∈ bands f

/-- Disjoint finite, labelled sound types, even when two bands have equal size. -/
abbrev Letter (sizes : Band → Nat) := (g : Band) × Fin (sizes g)

def baseSize (sz : Band → Nat) : Nat :=
  sz .vowel + sz .hub + sz .semiNasal + sz .voiced + sz .voiceless + sz .sibilant

def FiveWord (sz : Band → Nat) (w : List (Letter sz)) : Prop :=
  CompleteWord w ∧ ∀ f, Realizes w (fun x => x.1 ∈ bands f)

def OneHub {sz : Band → Nat} (w : List (Letter sz)) : Prop :=
  (w.filter (fun x => decide (x.1 = .hub))).length = 1

/-- Capacity is an upper limit for each individual type. Coverage still
    requires at least one copy of every type. Shared interval labels are allowed. -/
def AtLeastOneMore {sz : Band → Nat} (cap : Letter sz → Nat)
    (twice : List Band) : Prop :=
  ∀ x, (if x.1 ∈ twice then 2 else 1) ≤ cap x

def CapacityClaim : Prop :=
  ∀ sz : Band → Nat, (∀ g, 0 < sz g) → sz .hub = 1 →
  ∀ cap : Letter sz → Nat,
    (∃ w, FiveWord sz w ∧ ∀ x, w.count x ≤ cap x) ↔
      AtLeastOneMore cap [.hub] ∨ AtLeastOneMore cap [.voiced,.semiNasal] ∨
        AtLeastOneMore cap [.voiced,.voiceless]

def WeightedClaim : Prop :=
  ∀ sz : Band → Nat, (∀ g, 0 < sz g) → sz .hub = 1 →
    MinimumLength (FiveWord sz) (baseSize sz + 1) ∧
    MinimumLength (fun w => FiveWord sz w ∧ OneHub w)
      (baseSize sz + sz .voiced + min (sz .semiNasal) (sz .voiceless))

def MinimumCost {α : Type} (ok : List α → Prop) (price : α → Nat) (n : Nat) : Prop :=
  (∃ w, ok w ∧ (w.map price).sum = n) ∧ ∀ w, ok w → n ≤ (w.map price).sum

/-- This statement also allows different positive prices for individual sounds.
    'alphabet' lists every labelled type exactly once, in any order. -/
def PricedClaim : Prop :=
  ∀ sz : Band → Nat, (∀ g, 0 < sz g) → sz .hub = 1 →
  ∀ (alphabet : List (Letter sz)) (price : Letter sz → Nat),
  CompleteWord alphabet → alphabet.Nodup → (∀ x, 0 < price x) →
    let base := (alphabet.map price).sum
    let group := fun g : Band => ((alphabet.filter (fun x => decide (x.1 = g))).map price).sum
    let rest := group .voiced + min (group .semiNasal) (group .voiceless)
    MinimumCost (FiveWord sz) price (base + min (group .hub) rest) ∧
    MinimumCost (fun w => FiveWord sz w ∧ OneHub w) price (base + rest)

def SanskritFiveClaim (m : Matrix) : Prop :=
  let ok := fun w : List Sound => CompleteWord w ∧ ∀ f : Five, Realizes w (m (fiveKey f))
  MinimumLength ok 43 ∧ MinimumLength (fun w => ok w ∧ hOccurrences w = 1) 61

/-- Instantiate both datasets independently and prove this conjunction in the
    approved project. The declaration itself supplies no proof of its clauses. -/
def PublicationClaim (printed editorial : Matrix) : Prop :=
  SourceAgreement editorial ∧ FigureAgreement printed editorial ∧
  StockClaim editorial ∧ StockClaim printed ∧
  BoundariesClaim editorial ∧ BoundariesClaim printed ∧
  RepairClaim editorial ∧ RepairClaim printed ∧
  FiveAgreement editorial ∧ FiveAgreement printed ∧
  CapacityClaim ∧ WeightedClaim ∧ PricedClaim ∧ SanskritFiveClaim editorial ∧ SanskritFiveClaim printed

end Panini.Project3
