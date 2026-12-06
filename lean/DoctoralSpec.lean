import ExtensionSpec
import DoctoralAddressSpec
import DoctoralFinalSpec
import DoctoralQuartetSpec
import DoctoralPanelCountSpec
import DoctoralDiagramDataSpec

/-! Public, proof-independent interface for the three doctoral investigations. -/
set_option autoImplicit false
namespace Panini.Project3

def DoctoralClaim : Prop :=
  (ExtensionClaim) ∧
  (AllMarkers.HistoricalClaim) ∧
  (AllMarkers.SourceMinimumClaim) ∧
  (AllMarkers.LiteralMinimumClaim) ∧
  (AllMarkers.AddressClaim AllMarkers.sourceName Edition.editorial) ∧
  (AllMarkers.AddressClaim AllMarkers.figureName Edition.printed) ∧
  (AllMarkers.LengthClaim AllMarkers.sourceName Edition.editorial) ∧
  (AllMarkers.LengthClaim AllMarkers.figureName Edition.printed) ∧
  (AllMarkers.MixedMinimumClaim) ∧
  (AllMarkers.FinalClaim) ∧
  (AllMarkers.QuartetClaim AllMarkers.wordSource AllMarkers.sourceName Edition.editorial) ∧
  (AllMarkers.QuartetClaim AllMarkers.wordFigure AllMarkers.figureName Edition.printed) ∧
  (DoctoralPanel.PanelClaim) ∧
  (DoctoralPanel.Counts.PatelClaim) ∧
  (DoctoralDiagram.CorrespondenceClaim) ∧
  (DoctoralDiagram.ClarificationClaim) ∧
  (DoctoralDiagram.RegisteredClaim) ∧
  (DoctoralDiagram.PlanetBudgetClaim)

end Panini.Project3
