import DoctoralMarkerSpec
import EditionProofs

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 24000000
namespace Panini.Project3.AllMarkers
open Edition

instance (l : Layout) : Decidable (Lawful l) := by unfold Lawful; infer_instance
instance (l : Layout) (n : Spelling) (p : Sound → Prop) [DecidablePred p] :
    Decidable (RowOK l n p) := by unfold RowOK; infer_instance

theorem history : HistoricalClaim := by
  refine ⟨by decide, ?_, by decide, ?_, ?_⟩
  · change ∀ s : Sound, s ∈ historicalWord
    decide
  · intro k; cases k <;> decide
  · intro k; cases k <;> decide

theorem sourceWitness : Fits wordSource sourceName editorial damaged := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · change ∀ s : Sound, s ∈ wordSource.word
    decide
  · intro k; cases k <;> decide

theorem figureWitness : Fits wordFigure figureName printed damaged := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · change ∀ s : Sound, s ∈ wordFigure.word
    decide
  · intro k; cases k <;> decide

theorem mixedSourceWitness : Fits wordSource sourceName printed (Key.row28 :: damaged) := by
  refine ⟨by decide, sourceWitness.2.1, by decide, ?_⟩
  intro k; cases k <;> decide

theorem sourceLoss : ∀ k s, s ∈ block wordSource (sourceName k) ↔
    editorial k s ∧ ¬ (k ∈ damaged ∧ s = .h) := by
  intro k; cases k <;> decide

theorem figureLoss : ∀ k s, s ∈ block wordFigure (figureName k) ↔
    printed k s ∧ ¬ (k ∈ damaged ∧ s = .h) := by
  intro k; cases k <;> decide

end Panini.Project3.AllMarkers
