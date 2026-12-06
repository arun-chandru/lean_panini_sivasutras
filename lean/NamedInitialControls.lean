import NamedInitialSpec
import EditionProofs

/-! The transmitted word with both occurrences of h meets all 41 named
requirements under each membership profile. Every block is taken at its
specified historical occurrence, including the separate row-28 endpoints. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 32000000
set_option maxRecDepth 16000
namespace Panini.Project3.NamedInitialControls
open Panini.Project3.Edition

private def start (k : Key) := (reading k).startPos - 1
private def stop (k : Key) (figure : Bool) : Nat :=
  let line := if figure && decide (k = .row28) then 10 else (reading k).endRow
  (throughLine line).length

private def tail (k : Key) (figure : Bool) : List Sound :=
  (historicalWord.drop (start k + 1)).take (stop k figure - (start k + 1))

private def checked (m : Matrix) (figure : Bool) (k : Key) : Prop :=
  historicalWord = historicalWord.take (start k) ++ ((reading k).initial :: tail k figure) ++
    historicalWord.drop (stop k figure) ∧
    ∀ s, s ∈ (reading k).initial :: tail k figure ↔ m k s

private instance (m : Matrix) [∀ k s, Decidable (m k s)] (figure : Bool) (k : Key) :
    Decidable (checked m figure k) := by unfold checked; infer_instance

private theorem covers (m : Matrix) (figure : Bool) (ok : ∀ k, checked m figure k) :
    NamedCovers m [] historicalWord := by
  refine ⟨?_, ?_⟩
  · change ∀ s : Sound, s ∈ historicalWord
    decide
  intro k _
  exact ⟨_, tail k figure, _, (ok k).1, (ok k).2⟩

theorem historicalStarts : hOccurrences historicalWord = 2 ∧
    NamedCovers editorial [] historicalWord ∧ NamedCovers printed [] historicalWord :=
  ⟨by decide, covers editorial false (by intro k; cases k <;> decide),
   covers printed true (by intro k; cases k <;> decide)⟩

end Panini.Project3.NamedInitialControls
