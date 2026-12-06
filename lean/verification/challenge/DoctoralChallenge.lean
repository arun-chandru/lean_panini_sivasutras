import DoctoralSpec
open Panini.Project3
set_option warningAsError false

theorem Panini.Project3.ExtensionAssembly.publication : ExtensionClaim := by sorry
theorem Panini.Project3.AllMarkers.history : AllMarkers.HistoricalClaim := by sorry
theorem Panini.Project3.AllMarkers.editorial : AllMarkers.SourceMinimumClaim := by sorry
theorem Panini.Project3.AllMarkers.printed : AllMarkers.LiteralMinimumClaim := by sorry
theorem Panini.Project3.AllMarkers.sourceAddresses : AllMarkers.AddressClaim AllMarkers.sourceName Edition.editorial := by sorry
theorem Panini.Project3.AllMarkers.figureAddresses : AllMarkers.AddressClaim AllMarkers.figureName Edition.printed := by sorry
theorem Panini.Project3.AllMarkers.sourceLength : AllMarkers.LengthClaim AllMarkers.sourceName Edition.editorial := by sorry
theorem Panini.Project3.AllMarkers.figureLength : AllMarkers.LengthClaim AllMarkers.figureName Edition.printed := by sorry
theorem Panini.Project3.AllMarkers.mixed : AllMarkers.MixedMinimumClaim := by sorry
theorem Panini.Project3.AllMarkers.finals : AllMarkers.FinalClaim := by sorry
theorem Panini.Project3.AllMarkers.sourceQuartet : AllMarkers.QuartetClaim AllMarkers.wordSource AllMarkers.sourceName Edition.editorial := by sorry
theorem Panini.Project3.AllMarkers.figureQuartet : AllMarkers.QuartetClaim AllMarkers.wordFigure AllMarkers.figureName Edition.printed := by sorry
theorem Panini.Project3.DoctoralPanel.sourceOrder : DoctoralPanel.SourceOrderClaim := by sorry
theorem Panini.Project3.DoctoralPanel.editorialSchedule : DoctoralPanel.ScheduleClaim Edition.editorial := by sorry
theorem Panini.Project3.DoctoralPanel.printedSchedule : DoctoralPanel.ScheduleClaim Edition.printed := by sorry
theorem Panini.Project3.DoctoralPanel.editorialCases : DoctoralPanel.CaseClaim Edition.editorial := by sorry
theorem Panini.Project3.DoctoralPanel.printedCases : DoctoralPanel.CaseClaim Edition.printed := by sorry
theorem Panini.Project3.DoctoralPanel.editorialLiterary : DoctoralPanel.LiteraryClaim Edition.editorial := by sorry
theorem Panini.Project3.DoctoralPanel.printedLiterary : DoctoralPanel.LiteraryClaim Edition.printed := by sorry
theorem Panini.Project3.DoctoralPanel.editorialIdentification : DoctoralPanel.IdentifiesClaim Edition.editorial := by sorry
theorem Panini.Project3.DoctoralPanel.printedIdentification : DoctoralPanel.IdentifiesClaim Edition.printed := by sorry
theorem Panini.Project3.DoctoralPanel.features : DoctoralPanel.FeaturesClaim := by sorry
theorem Panini.Project3.DoctoralPanel.checked : DoctoralPanel.PanelClaim := by sorry
theorem Panini.Project3.DoctoralPanel.Counts.patel : DoctoralPanel.Counts.PatelClaim := by sorry
theorem Panini.Project3.DoctoralDiagram.correspondence : DoctoralDiagram.CorrespondenceClaim := by sorry
theorem Panini.Project3.DoctoralDiagram.clarification : DoctoralDiagram.ClarificationClaim := by sorry
theorem Panini.Project3.DoctoralDiagram.registered : DoctoralDiagram.RegisteredClaim := by sorry
theorem Panini.Project3.DoctoralDiagram.planetBudget : DoctoralDiagram.PlanetBudgetClaim := by sorry
theorem Panini.Project3.DoctoralAssembly.publication : DoctoralClaim := by sorry
