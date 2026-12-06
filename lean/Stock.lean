import StockBase
import HistoricalEnds
import Repair
namespace Panini.Project3.Edition
theorem editorialStock : StockClaim editorial :=
  stockFromFixedAndRepair _ editorialBoundaries.1 RepairProof.editorialRepair
theorem printedStock : StockClaim printed :=
  stockFromFixedAndRepair _ printedBoundaries.1 RepairProof.printedRepair
end Panini.Project3.Edition
