import DoctoralSpec
import ExtensionAssembly
import DoctoralAddress
import DoctoralFinal
import DoctoralQuartet
import DoctoralPanelCount
import DoctoralDiagramData

set_option autoImplicit false
set_option warningAsError true
namespace Panini.Project3.DoctoralAssembly

theorem publication : DoctoralClaim :=
  ⟨ExtensionAssembly.publication,
   AllMarkers.history,
   AllMarkers.editorial,
   AllMarkers.printed,
   AllMarkers.sourceAddresses,
   AllMarkers.figureAddresses,
   AllMarkers.sourceLength,
   AllMarkers.figureLength,
   AllMarkers.mixed,
   AllMarkers.finals,
   AllMarkers.sourceQuartet,
   AllMarkers.figureQuartet,
   DoctoralPanel.checked,
   DoctoralPanel.Counts.patel,
   DoctoralDiagram.correspondence,
   DoctoralDiagram.clarification,
   DoctoralDiagram.registered,
   DoctoralDiagram.planetBudget⟩

end Panini.Project3.DoctoralAssembly
