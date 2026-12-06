import Edition

/-! A fourteen-line alphabet with the original marker labels and their original order.
Every line is nonempty. Ordinary sounds may repeat. The shared start convention is
the first occurrence of the spoken initial in the entire word. Two uses of aṆ
are disambiguated by the attested use of the earlier or later Ṇ. -/
set_option autoImplicit false
namespace Panini.Project3.AllMarkers

structure Spelling where
  initial : Sound
  terminal : Marker
  later : Bool

/-- The one repeated terminal is Ṇ. With all other glyphs the occurrence flag
has no effect. Zero-based slots enumerate all fourteen historical markers. -/
def slot (n : Spelling) : Fin 14 :=
  match n.terminal with
  | .retroN => if n.later then 5 else 0
  | .k => 1 | .velN => 2 | .c => 3 | .retroT => 4 | .m => 6
  | .palN => 7 | .retroS => 8 | .palS => 9 | .v => 10
  | .y => 11 | .r => 12 | .l => 13

def sourceName (k : Key) : Spelling :=
  ⟨(reading k).initial, (reading k).stop,
    match k with | .aNSecond | .iN | .yaN => true | _ => false⟩

/-- The *spellings* printed beside the two exceptional rows of Figure 3.4.
Its membership matrix is supplied independently. -/
def figureName (k : Key) : Spelling :=
  match k with
  | .row18 => ⟨.retN, .m, false⟩
  | .row28 => ⟨.bh, .palS, false⟩
  | _ => sourceName k

structure Layout where
  word : List Sound
  finish : Fin 14 → Nat

def Lawful (l : Layout) : Prop :=
  0 < l.finish 0 ∧
  (∀ a b : Fin 14, a.val < b.val → l.finish a < l.finish b) ∧
  l.finish 13 = l.word.length

/-- Arithmetic tags allow an executable index lookup without axioms or a choice
of an equality instance when importing this proof-free specification. -/
def soundId : Sound → Nat
  | .a => 0
  | .i => 1
  | .u => 2
  | .vocalicR => 3
  | .vocalicL => 4
  | .e => 5
  | .o => 6
  | .ai => 7
  | .au => 8
  | .h => 9
  | .y => 10
  | .v => 11
  | .r => 12
  | .l => 13
  | .palN => 14
  | .m => 15
  | .velN => 16
  | .retN => 17
  | .n => 18
  | .jh => 19
  | .bh => 20
  | .gh => 21
  | .retDh => 22
  | .dh => 23
  | .j => 24
  | .b => 25
  | .g => 26
  | .retD => 27
  | .d => 28
  | .kh => 29
  | .ph => 30
  | .ch => 31
  | .retTh => 32
  | .th => 33
  | .c => 34
  | .retT => 35
  | .t => 36
  | .k => 37
  | .p => 38
  | .palS => 39
  | .retS => 40
  | .dentalS => 41

def start (l : Layout) (n : Spelling) : Nat := (l.word.map soundId).idxOf (soundId n.initial)

def block (l : Layout) (n : Spelling) : List Sound :=
  (l.word.take (l.finish (slot n))).drop (start l n)

def RowOK (l : Layout) (n : Spelling) (row : Sound → Prop) : Prop :=
  start l n < l.finish (slot n) ∧ l.finish (slot n) ≤ l.word.length ∧
  l.word[start l n]? = some n.initial ∧ ∀ s, row s ↔ s ∈ block l n

def Fits (l : Layout) (names : Key → Spelling) (m : Matrix) (xs : List Key) : Prop :=
  Lawful l ∧ CompleteWord l.word ∧ hOccurrences l.word = 1 ∧
    ∀ k, k ∉ xs → RowOK l (names k) (m k)

def historicalLayout : Layout :=
  ⟨historicalWord, fun t => (throughLine (t.val + 1)).length⟩

/-- Keep all fourteen markers, replace the final h with dental s.
For the literal figure only, reverse the order of the two adjacent nasals
ṅ and ṇ in line 7 to make printed ṇM denote the printed three cells. -/
def wordSource : Layout :=
  ⟨historicalWord.take 42 ++ [.dentalS], historicalLayout.finish⟩

def wordFigure : Layout :=
  ⟨wordSource.word.map (fun s => match s with | .retN => .velN | .velN => .retN | x => x),
   historicalLayout.finish⟩

def damaged : List Key := [.jhaL,.shaL,.raL,.vaL]

def HistoricalClaim : Prop :=
  Lawful historicalLayout ∧ CompleteWord historicalWord ∧ hOccurrences historicalWord = 2 ∧
  (∀ k, (slot (sourceName k)).val + 1 = (reading k).endRow ∧
    start historicalLayout (sourceName k) + 1 = (reading k).startPos ∧
    RowOK historicalLayout (sourceName k) (Edition.editorial k)) ∧
  (∀ k s, s ∈ block historicalLayout (figureName k) ↔
    Edition.printed k s ∧ ¬ (k = .row18 ∧ s = .velN))

def MinimumClaim (l : Layout) (names : Key → Spelling) (m : Matrix) : Prop :=
  (∀ layout xs, Fits layout names m xs → 4 ≤ xs.length) ∧
  Fits l names m damaged ∧ l.word.length = 43 ∧
  (∀ k s, s ∈ block l (names k) ↔ m k s ∧ ¬ (k ∈ damaged ∧ s = .h))

abbrev SourceMinimumClaim := MinimumClaim wordSource sourceName Edition.editorial
abbrev LiteralMinimumClaim := MinimumClaim wordFigure figureName Edition.printed

end Panini.Project3.AllMarkers
