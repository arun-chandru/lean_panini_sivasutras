import ReaderSpec
import DoctoralAssembly
import LateLPair
import WeakStart
import ReverseProfile
import ArbitraryPrefix
import RetainedData

/-! Native examiner-side type challenges. The first two instances use the
independent wording in ReaderSpec. Each subsequent example asks the kernel
to match an explicitly supplied proposition with the public theorem. -/
set_option autoImplicit false
set_option warningAsError true
open Panini.Project3

example : ReaderSpec.CentralQuestion AllMarkers.wordSource AllMarkers.sourceName Edition.editorial :=
  AllMarkers.sourceQuartet
example : ReaderSpec.CentralQuestion AllMarkers.wordFigure AllMarkers.figureName Edition.printed :=
  AllMarkers.figureQuartet

example : ExtensionClaim :=
  Panini.Project3.ExtensionAssembly.publication
#print axioms Panini.Project3.ExtensionAssembly.publication

example : AllMarkers.HistoricalClaim :=
  Panini.Project3.AllMarkers.history
#print axioms Panini.Project3.AllMarkers.history

example : AllMarkers.SourceMinimumClaim :=
  Panini.Project3.AllMarkers.editorial
#print axioms Panini.Project3.AllMarkers.editorial

example : AllMarkers.LiteralMinimumClaim :=
  Panini.Project3.AllMarkers.printed
#print axioms Panini.Project3.AllMarkers.printed

example : AllMarkers.AddressClaim AllMarkers.sourceName Edition.editorial :=
  Panini.Project3.AllMarkers.sourceAddresses
#print axioms Panini.Project3.AllMarkers.sourceAddresses

example : AllMarkers.AddressClaim AllMarkers.figureName Edition.printed :=
  Panini.Project3.AllMarkers.figureAddresses
#print axioms Panini.Project3.AllMarkers.figureAddresses

example : AllMarkers.LengthClaim AllMarkers.sourceName Edition.editorial :=
  Panini.Project3.AllMarkers.sourceLength
#print axioms Panini.Project3.AllMarkers.sourceLength

example : AllMarkers.LengthClaim AllMarkers.figureName Edition.printed :=
  Panini.Project3.AllMarkers.figureLength
#print axioms Panini.Project3.AllMarkers.figureLength

example : AllMarkers.MixedMinimumClaim :=
  Panini.Project3.AllMarkers.mixed
#print axioms Panini.Project3.AllMarkers.mixed

example : AllMarkers.FinalClaim :=
  Panini.Project3.AllMarkers.finals
#print axioms Panini.Project3.AllMarkers.finals

example : AllMarkers.QuartetClaim AllMarkers.wordSource AllMarkers.sourceName Edition.editorial :=
  Panini.Project3.AllMarkers.sourceQuartet
#print axioms Panini.Project3.AllMarkers.sourceQuartet

example : AllMarkers.QuartetClaim AllMarkers.wordFigure AllMarkers.figureName Edition.printed :=
  Panini.Project3.AllMarkers.figureQuartet
#print axioms Panini.Project3.AllMarkers.figureQuartet

example : DoctoralPanel.SourceOrderClaim :=
  Panini.Project3.DoctoralPanel.sourceOrder
#print axioms Panini.Project3.DoctoralPanel.sourceOrder

example : DoctoralPanel.ScheduleClaim Edition.editorial :=
  Panini.Project3.DoctoralPanel.editorialSchedule
#print axioms Panini.Project3.DoctoralPanel.editorialSchedule

example : DoctoralPanel.ScheduleClaim Edition.printed :=
  Panini.Project3.DoctoralPanel.printedSchedule
#print axioms Panini.Project3.DoctoralPanel.printedSchedule

example : DoctoralPanel.CaseClaim Edition.editorial :=
  Panini.Project3.DoctoralPanel.editorialCases
#print axioms Panini.Project3.DoctoralPanel.editorialCases

example : DoctoralPanel.CaseClaim Edition.printed :=
  Panini.Project3.DoctoralPanel.printedCases
#print axioms Panini.Project3.DoctoralPanel.printedCases

example : DoctoralPanel.LiteraryClaim Edition.editorial :=
  Panini.Project3.DoctoralPanel.editorialLiterary
#print axioms Panini.Project3.DoctoralPanel.editorialLiterary

example : DoctoralPanel.LiteraryClaim Edition.printed :=
  Panini.Project3.DoctoralPanel.printedLiterary
#print axioms Panini.Project3.DoctoralPanel.printedLiterary

example : DoctoralPanel.IdentifiesClaim Edition.editorial :=
  Panini.Project3.DoctoralPanel.editorialIdentification
#print axioms Panini.Project3.DoctoralPanel.editorialIdentification

example : DoctoralPanel.IdentifiesClaim Edition.printed :=
  Panini.Project3.DoctoralPanel.printedIdentification
#print axioms Panini.Project3.DoctoralPanel.printedIdentification

example : DoctoralPanel.FeaturesClaim :=
  Panini.Project3.DoctoralPanel.features
#print axioms Panini.Project3.DoctoralPanel.features

example : DoctoralPanel.PanelClaim :=
  Panini.Project3.DoctoralPanel.checked
#print axioms Panini.Project3.DoctoralPanel.checked

example : DoctoralPanel.Counts.PatelClaim :=
  Panini.Project3.DoctoralPanel.Counts.patel
#print axioms Panini.Project3.DoctoralPanel.Counts.patel

example : DoctoralDiagram.CorrespondenceClaim :=
  Panini.Project3.DoctoralDiagram.correspondence
#print axioms Panini.Project3.DoctoralDiagram.correspondence

example : DoctoralDiagram.ClarificationClaim :=
  Panini.Project3.DoctoralDiagram.clarification
#print axioms Panini.Project3.DoctoralDiagram.clarification

example : DoctoralDiagram.RegisteredClaim :=
  Panini.Project3.DoctoralDiagram.registered
#print axioms Panini.Project3.DoctoralDiagram.registered

example : DoctoralDiagram.PlanetBudgetClaim :=
  Panini.Project3.DoctoralDiagram.planetBudget
#print axioms Panini.Project3.DoctoralDiagram.planetBudget

example : DoctoralClaim :=
  Panini.Project3.DoctoralAssembly.publication
#print axioms Panini.Project3.DoctoralAssembly.publication

example : LateLPair.Claim AllMarkers.sourceName Edition.editorial :=
  Panini.Project3.LateLPair.source
#print axioms Panini.Project3.LateLPair.source

example : LateLPair.Claim AllMarkers.figureName Edition.printed :=
  Panini.Project3.LateLPair.figure
#print axioms Panini.Project3.LateLPair.figure

example : AllMarkers.ReviewClaim AllMarkers.wordSource AllMarkers.sourceName Edition.editorial :=
  Panini.Project3.AllMarkers.reviewWeakSource
#print axioms Panini.Project3.AllMarkers.reviewWeakSource

example : AllMarkers.ReviewClaim AllMarkers.wordFigure AllMarkers.figureName Edition.printed :=
  Panini.Project3.AllMarkers.reviewWeakFigure
#print axioms Panini.Project3.AllMarkers.reviewWeakFigure

example : AllMarkers.Fits AllMarkers.wordFigure AllMarkers.figureName Edition.editorial (Key.row28 :: AllMarkers.damaged) ∧ AllMarkers.wordFigure.word.length = 43 :=
  Panini.Project3.AllMarkers.reverseWitnessTest
#print axioms Panini.Project3.AllMarkers.reverseWitnessTest

example : ∀ {l : AllMarkers.Layout} {xs : List Key}, AllMarkers.Fits l AllMarkers.figureName Edition.editorial xs → xs.length ≤ 5 → xs.length = 5 ∧ ∀ k : Key, k ∈ xs ↔ k ∈ (Key.row28 :: AllMarkers.damaged) :=
  Panini.Project3.AllMarkers.reverseOmissionsTest
#print axioms Panini.Project3.AllMarkers.reverseOmissionsTest

example : AllMarkers.ArbitraryPrefix.PrefixClaim AllMarkers.sourceName Edition.editorial :=
  Panini.Project3.AllMarkers.ArbitraryPrefix.source
#print axioms Panini.Project3.AllMarkers.ArbitraryPrefix.source

example : AllMarkers.ArbitraryPrefix.PrefixClaim AllMarkers.figureName Edition.printed :=
  Panini.Project3.AllMarkers.ArbitraryPrefix.figure
#print axioms Panini.Project3.AllMarkers.ArbitraryPrefix.figure

example : AllMarkers.ArbitraryPrefix.MinimumLengthClaim AllMarkers.sourceName Edition.editorial :=
  Panini.Project3.AllMarkers.ArbitraryPrefix.sourceMinimumLength
#print axioms Panini.Project3.AllMarkers.ArbitraryPrefix.sourceMinimumLength

example : AllMarkers.ArbitraryPrefix.MinimumLengthClaim AllMarkers.figureName Edition.printed :=
  Panini.Project3.AllMarkers.ArbitraryPrefix.figureMinimumLength
#print axioms Panini.Project3.AllMarkers.ArbitraryPrefix.figureMinimumLength

example : AllMarkers.ArbitraryPrefix.MinimumEndingsClaim AllMarkers.sourceName Edition.editorial :=
  Panini.Project3.AllMarkers.ArbitraryPrefix.sourceMinimumEndings
#print axioms Panini.Project3.AllMarkers.ArbitraryPrefix.sourceMinimumEndings

example : AllMarkers.ArbitraryPrefix.MinimumEndingsClaim AllMarkers.figureName Edition.printed :=
  Panini.Project3.AllMarkers.ArbitraryPrefix.figureMinimumEndings
#print axioms Panini.Project3.AllMarkers.ArbitraryPrefix.figureMinimumEndings

example : ∀ {l : AllMarkers.Layout} {n n' : Key → AllMarkers.Spelling} {m m' : Matrix} {xs : List Key}, AllMarkers.AgreeOnRetained n n' m m' xs → (AllMarkers.Fits l n m xs ↔ AllMarkers.Fits l n' m' xs) :=
  Panini.Project3.AllMarkers.fits_iff_of_retained_data
#print axioms Panini.Project3.AllMarkers.fits_iff_of_retained_data

example : ∀ {l : AllMarkers.Layout} {n n' : Key → AllMarkers.Spelling} {m m' : Matrix} {xs : List Key}, AllMarkers.AgreeOnRetained n n' m m' xs → (AllMarkers.ReviewFits l n m xs ↔ AllMarkers.ReviewFits l n' m' xs) :=
  Panini.Project3.AllMarkers.reviewFits_iff_of_retained_data
#print axioms Panini.Project3.AllMarkers.reviewFits_iff_of_retained_data
