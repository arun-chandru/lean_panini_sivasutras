import Spec

/-! Replicated labels in one-dimensional set diagrams. The five extents are the
historical figure in Dürrschnabel and Priss (2024), not present-day memberships.
A point belongs to its interval by position. A label belongs to the represented
set precisely when at least one of its occurrences is in that interval. -/
set_option autoImplicit false
namespace Panini.Project3.SetDiagram

inductive Country where
  | bulgaria | croatia | germany | ireland | norway | sweden | switzerland
  deriving DecidableEq

inductive Body where | eea | efta | union | euro | schengen
  deriving DecidableEq

open Country

def extent : Body → List Country
  | .eea => [bulgaria, germany, ireland, norway, sweden]
  | .efta => [norway, switzerland]
  | .union => [bulgaria, croatia, germany, ireland, sweden]
  | .euro => [croatia, germany, ireland]
  | .schengen => [croatia, germany, norway, sweden, switzerland]

def Layout (w : List Country) : Prop :=
  CompleteWord w ∧ ∀ body : Body, Realizes w (fun x => x ∈ extent body)

def EuropeClaim : Prop :=
  MinimumLength Layout 9 ∧
  (∃ w, Layout w ∧ w.length = 9 ∧ w.count croatia = 2 ∧ w.count germany = 2) ∧
  (∃ w, Layout w ∧ w.length = 9 ∧ w.count norway = 2 ∧ w.count sweden = 2)

end Panini.Project3.SetDiagram
