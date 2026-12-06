import Stock
import CompanionCost
import SanskritFive

/-! Public research claims on the two frozen, independently ingested editions. -/
set_option autoImplicit false
set_option warningAsError true
namespace Panini.Project3.Assembly

theorem sanskritFiveEditorial : SanskritFiveClaim Edition.editorial :=
  SanskritBridge.editorialFive Companion.weighted

theorem sanskritFivePrinted : SanskritFiveClaim Edition.printed :=
  SanskritBridge.printedFive Companion.weighted

theorem publication : PublicationClaim Edition.printed Edition.editorial :=
  ⟨Edition.sourceAgreement, Edition.figureAgreement,
   Edition.editorialStock, Edition.printedStock,
   Edition.editorialBoundaries, Edition.printedBoundaries,
   RepairProof.editorialRepair, RepairProof.printedRepair,
   Edition.fiveEditorial, Edition.fivePrinted,
   Companion.capacity, Companion.weighted, Companion.priced,
   sanskritFiveEditorial, sanskritFivePrinted⟩

end Panini.Project3.Assembly
