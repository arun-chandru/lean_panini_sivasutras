import DoctoralDiagramSpec

/-! Registered formal contexts in fcaR's concept-lattice tutorial, with their
published row and column order. Numeric indices are zero-based. -/
set_option autoImplicit false
namespace Panini.Project3.DoctoralDiagram

def extentsAt {a b : Nat} (table : List (List Nat)) (r : Fin a) (x : Fin b) : Prop :=
  x.val ∈ (table[r.val]?).getD []

def planetExtents : List (List Nat) := [[0,1,2,3,8],[6,7],[4,5],[0,1,2,3],[4,5,6,7,8],[2,3,4,5,6,7,8],[0,1]]
def waterExtents : List (List Nat) := [[0,1,2,3,4,5,6,7],[0,1,2,4,5],[2,3,5,6,7],[4,5,6,7],[6],[4,5,7],[0,1,2,3],[1,2,3],[3]]

abbrev planets : Fin 7 → Fin 9 → Prop := extentsAt planetExtents
abbrev water : Fin 9 → Fin 8 → Prop := extentsAt waterExtents
abbrev nested : Fin 3 → Fin 3 → Prop := extentsAt [[0], [0,1], [0,1,2]]
abbrev triangle : Fin 3 → Fin 3 → Prop := extentsAt [[0,1], [0,2], [1,2]]

def planetGroup (p : Fin 9) : Fin 5 := ⟨p.val/2, by omega⟩
def planetMembers (g : Fin 5) : List (Fin 9) := (List.finRange 9).filter (fun x => planetGroup x == g)

def clarifiedPlanets (r : Fin 7) (g : Fin 5) : Prop :=
  planets r ⟨2*g.val,by omega⟩

def RegisteredClaim : Prop :=
  MinimumLength (Word planets) 9 ∧ MinimumLength (Word water) 10 ∧
  MinimumLength (Word nested) 3 ∧ MinimumLength (Word triangle) 4

def PlanetBudgetClaim : Prop :=
  ∀ cap : Fin 9 → Nat, Budgeted planets cap ↔
    ∃ w : List (Fin 5), Word clarifiedPlanets w ∧ ∀ p : Fin 9, w.count (planetGroup p) ≤ cap p

end Panini.Project3.DoctoralDiagram
