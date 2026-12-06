import NamedInitialSpec
import EditionProofs

/-! A witness for both membership profiles. A span is initial zero-based start and
length. The row 28 span changes length across the two source tables. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000
namespace Panini.Project3.NamedInitial
open Panini.Project3.Edition

def omissions : List Key := [.jhaL, .shaL, .haSh]

private def nonH : List Sound :=
  soundTypes.filter (fun s => decide (s ≠ .h))

def witness : List Sound :=
  nonH.take 12 ++ [.h] ++ nonH.drop 12 ++ [.r, .v, .y] ++ nonH

private def editorialSpan : Key → Nat × Nat
  | .aK => (0, 5)
  | .aC => (0, 9)
  | .aT => (0, 13)
  | .aNFirst => (0, 3)
  | .aNSecond => (0, 14)
  | .aM => (0, 19)
  | .aL => (0, 42)
  | .aSh => (0, 29)
  | .iK => (1, 4)
  | .iC => (1, 8)
  | .iN => (1, 13)
  | .uK => (2, 3)
  | .eNg => (5, 2)
  | .eC => (5, 4)
  | .aiC => (7, 2)
  | .khaY => (29, 10)
  | .khaR => (29, 13)
  | .row18 => (16, 3)
  | .caR => (34, 8)
  | .chaV => (31, 6)
  | .jaSh => (24, 5)
  | .jhaY => (19, 20)
  | .jhaR => (19, 23)
  | .jhaSh => (19, 10)
  | .jhaRetroS => (19, 5)
  | .baSh => (25, 4)
  | .row28 => (20, 4)
  | .maY => (15, 24)
  | .yaPalN => (54, 11)
  | .yaN => (54, 4)
  | .yaM => (54, 9)
  | .yaY => (54, 29)
  | .yaR => (54, 32)
  | .raL => (11, 31)
  | .vaL => (10, 32)
  | .vaSh => (55, 18)
  | .shaR => (39, 3)
  | .haL => (12, 33)
  | _ => (0, 0)

private def printedSpan : Key → Nat × Nat
  | .row28 => (20, 9)
  | k => editorialSpan k

private def validSpan (w : List Sound) (initial : Sound) (row : List Sound) (p : Nat × Nat) : Prop :=
  let block := (w.drop p.1).take p.2
  block.head? = some initial ∧ ∀ s : Sound, s ∈ block ↔ s ∈ row

private instance (w : List Sound) (initial : Sound) (row : List Sound) (p : Nat × Nat) :
    Decidable (validSpan w initial row p) := by unfold validSpan; infer_instance

private theorem fromSpan {w row : List Sound} {initial : Sound} {p : Nat × Nat}
    (cert : validSpan w initial row p) : StartsWithRealization w initial (fun s => s ∈ row) := by
  obtain ⟨head, members⟩ := cert
  have split : w = w.take p.1 ++ (w.drop p.1).take p.2 ++ (w.drop p.1).drop p.2 := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  cases shape : (w.drop p.1).take p.2 with
  | nil => simp [shape] at head
  | cons s tail =>
    have eq : s = initial := by simpa [shape] using head
    subst s
    exact ⟨_, tail, _, by simpa [shape] using split, by simpa [shape] using members⟩

theorem witnessSize : witness.length = 86 ∧ hOccurrences witness = 1 := by decide

private theorem witnessComplete : CompleteWord witness := by
  change ∀ s : Sound, s ∈ witness
  decide

theorem editorialWitness : NamedCovers editorial omissions witness := by
  refine ⟨witnessComplete, ?_⟩
  intro k kept
  apply fromSpan (p := editorialSpan k)
  cases k <;> first | exact (kept (by decide)).elim | decide

theorem printedWitness : NamedCovers printed omissions witness := by
  refine ⟨witnessComplete, ?_⟩
  intro k kept
  apply fromSpan (p := printedSpan k)
  cases k <;> first | exact (kept (by decide)).elim | decide

end Panini.Project3.NamedInitial
