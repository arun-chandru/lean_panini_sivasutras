import DoctoralMarker

/-! Post-release supplement. Only two of the 41 addressed rows are required
in each trial. The marked word and its 14 nonempty lines are unrestricted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000
namespace Panini.Project3.LateLPair
open Edition AllMarkers

inductive Late where | jhaL | shaL | raL | vaL
def Late.key : Late → Key
  | .jhaL => .jhaL | .shaL => .shaL | .raL => .raL | .vaL => .vaL

def blocked (a : Key) (q : Late) : Bool :=
  match a, q with
  | .haL, _ | .haSh, _ => true
  | .aT, .jhaL | .aNSecond, .jhaL | .aM, .jhaL | .iN, .jhaL => true
  | .aT, .shaL | .aNSecond, .shaL | .aM, .shaL | .iN, .shaL | .aSh, .shaL => true
  | _, _ => false

def PairOK (l : Layout) (n : Key → Spelling) (m : Matrix) (a : Key) (q : Late) : Prop :=
  Lawful l ∧ CompleteWord l.word ∧ hOccurrences l.word = 1 ∧
    RowOK l (n a) (m a) ∧ RowOK l (n q.key) (m q.key)

private instance (l : Layout) (n : Key → Spelling) (m : Matrix)
    [∀ k s, Decidable (m k s)] (a : Key) (q : Late) : Decidable (PairOK l n m a q) := by
  unfold PairOK CompleteWord
  infer_instance

/-- A suffix covering the unique h covers every occurrence of y in a row
starting at that h, even if the row ends at an earlier boundary. -/
theorem hStartAgainstSuffix {w : List Sound} {earlier : Nat} {init : Sound}
    {p s : Sound → Prop} (one : hOccurrences w = 1)
    (first : EndsAt w .h p earlier) (lastRow : EndsAt w init s w.length)
    (py : p .y) (sh : s .h) (sy : ¬ s .y) : False := by
  obtain ⟨i, _, bound, atH, rowP⟩ := first
  obtain ⟨j, _, _, _, rowS⟩ := lastRow
  obtain ⟨k, jk, _, hk⟩ := (rowS .h).mp sh
  have same := RepairProof.eq_index_of_only_h (by omega : hOccurrences w ≤ 1) atH hk
  obtain ⟨t, it, te, yt⟩ := (rowP .y).mp py
  exact sy ((rowS .y).mpr ⟨t, by omega, by omega, yt⟩)

private def conflict (n : Key → Spelling) (m : Matrix) (a : Key) (q : Late) : Prop :=
  ((n a).initial = .h ∧ slot (n q.key) = 13 ∧ m a .y ∧ m q.key .h ∧ ¬ m q.key .y) ∨
  (m a .h ∧ m q.key .h ∧ ¬ m a (n q.key).initial ∧ ¬ m q.key (n a).initial)

private instance (n : Key → Spelling) (m : Matrix)
    [∀ k s, Decidable (m k s)] (a : Key) (q : Late) : Decidable (conflict n m a q) := by
  unfold conflict
  infer_instance

private theorem impossible {l : Layout} {n : Key → Spelling} {m : Matrix} {a : Key} {q : Late}
    (bad : conflict n m a q) (ok : PairOK l n m a q) : False := by
  obtain ⟨law, _, one, leftRow, rightRow⟩ := ok
  rcases bad with ⟨ih,fl,py,sh,sy⟩ | ⟨ph,sh,forbidB,forbidA⟩
  · have f := leftRow.toEndsAt
    have r := rightRow.toEndsAt
    rw [ih] at f
    rw [fl, law.2.2] at r
    exact hStartAgainstSuffix one f r py sh sy
  · exact NamedInitial.incompatibleStarts one leftRow.toNamed rightRow.toNamed ph sh forbidB forbidA

inductive Plan where | lastH | afterR | afterJh
def choose (a : Key) (q : Late) : Plan :=
  match a, q with
  | .aSh, .jhaL => .afterJh
  | .aT, _ | .aNSecond, _ | .aM, _ | .iN, _ | .aSh, _ => .afterR
  | _, _ => .lastH

def planWord (p : Plan) : List Sound :=
  let historicalPrefix := historicalWord.take 42
  let bare := historicalPrefix.erase .h
  match p with
  | .lastH => historicalPrefix.take 9 ++ [.y] ++ historicalPrefix.drop 10 ++ [.h]
  | .afterR => bare.take 12 ++ [.h] ++ bare.drop 12 ++ [.dentalS]
  | .afterJh => bare.take 19 ++ [.h] ++ bare.drop 19 ++ [.dentalS]

def layout (fig : Bool) (p : Plan) : Layout :=
  let word := planWord p
  let swap := fun x : Sound => match x with
    | .velN => Sound.retN | .retN => .velN | other => other
  ⟨if fig then word.map swap else word, historicalLayout.finish⟩

/-- The omitted 39 names have no obligations in this classification. -/
def Claim (n : Key → Spelling) (m : Matrix) : Prop :=
  ∀ a : Key, a ∉ damaged → ∀ q : Late,
    ((∃ l, PairOK l n m a q) ↔ blocked a q = false)

private theorem combine (fig : Bool) (n : Key → Spelling) (m : Matrix)
    (neg : ∀ a q, blocked a q = true → conflict n m a q)
    (pos : ∀ a q, a ∉ damaged → blocked a q = false → PairOK (layout fig (choose a q)) n m a q) :
    Claim n m := by
  intro a outside q
  constructor
  · rintro ⟨l,h⟩
    cases test : blocked a q with
    | false => rfl
    | true => exact False.elim (impossible (neg a q test) h)
  · intro h
    exact ⟨_,pos a q outside h⟩

theorem source : Claim sourceName editorial := by
  apply combine false
  · intro a q
    cases a <;> cases q <;> decide
  · intro a q
    cases a <;> cases q <;> decide

theorem figure : Claim figureName printed := by
  apply combine true
  · intro a q
    cases a <;> cases q <;> decide
  · intro a q
    cases a <;> cases q <;> decide

#print axioms Panini.Project3.LateLPair.source
#print axioms Panini.Project3.LateLPair.figure
end Panini.Project3.LateLPair
