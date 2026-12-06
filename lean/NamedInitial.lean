import NamedInitialGeometry
import NamedInitialWitness
import StockBase

/-! The full minimum-deletion classification for pronounced initial sounds.
The proof uses the K(4,2) incompatibilities and two additional overlapping
triples to derive the unique three keys, for words of unrestricted length. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
namespace Panini.Project3.NamedInitial
open Panini.Project3.Edition

private def vowels : List Key := [.aT, .aNSecond, .aM, .iN]
private def stops : List Key := [.jhaL, .shaL]

private def crossFacts (m : Matrix) (a b : Key) : Prop :=
  m a .h ∧ m b .h ∧ ¬ m a (reading b).initial ∧ ¬ m b (reading a).initial

private def forkFacts (m : Matrix) (a b : Key) : Prop :=
  m a .h ∧ m b .h ∧ ¬ m b (reading a).initial ∧ m b .dentalS ∧
  ¬ m a .dentalS ∧ ¬ m .haSh .dentalS ∧ m .haSh .y ∧ ¬ m b .y

private instance (m : Matrix) [∀ k s, Decidable (m k s)] (a b : Key) :
    Decidable (crossFacts m a b) := by unfold crossFacts; infer_instance

private instance (m : Matrix) [∀ k s, Decidable (m k s)] (a b : Key) :
    Decidable (forkFacts m a b) := by unfold forkFacts; infer_instance

private theorem noFour {xs : List Key} (small : xs.length ≤ 3) (a b c d : Key)
    (nd : [a,b,c,d].Nodup) (ma : a ∈ xs) (mb : b ∈ xs)
    (mc : c ∈ xs) (md : d ∈ xs) : False := by
  have incl (k : Key) (h : k ∈ [a,b,c,d]) : k ∈ xs := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> assumption
  have count := requiredLength _ _ nd incl
  change 4 ≤ xs.length at count
  omega

private theorem minimum (m : Matrix)
    (cross : ∀ a ∈ vowels, ∀ b ∈ stops, crossFacts m a b)
    (firstFork : forkFacts m .aT .raL) (secondFork : forkFacts m .iN .vaL)
    (upper : NamedCovers m omissions witness) : NamedMinimumClaim m := by
  intro xs small
  constructor
  · rintro ⟨w, covers, one⟩
    have edge (a b : Key) (ha : a ∈ vowels) (hb : b ∈ stops) :
        a ∈ xs ∨ b ∈ xs := by
      by_cases da : a ∈ xs
      · exact Or.inl da
      by_cases db : b ∈ xs
      · exact Or.inr db
      obtain ⟨ph, qh, nb, na⟩ := cross a ha b hb
      exact (incompatibleStarts one (covers.2 _ da) (covers.2 _ db) ph qh nb na).elim
    have right (b : Key) (hb : b ∈ stops) : b ∈ xs := by
      by_cases db : b ∈ xs
      · exact db
      have left (a : Key) (ha : a ∈ vowels) : a ∈ xs :=
        (edge a b ha hb).resolve_right db
      exact (noFour small .aT .aNSecond .aM .iN (by decide)
        (left _ (by decide)) (left _ (by decide))
        (left _ (by decide)) (left _ (by decide))).elim
    have jh := right .jhaL (by decide)
    have sh := right .shaL (by decide)
    have fork (a b : Key) (facts : forkFacts m a b) (keep : Key.haSh ∉ xs) :
        a ∈ xs ∨ b ∈ xs := by
      by_cases da : a ∈ xs
      · exact Or.inl da
      by_cases db : b ∈ xs
      · exact Or.inr db
      obtain ⟨ph,qh,na,hs,ps,rs,ry,qy⟩ := facts
      exact (trappedHubRow one (covers.2 _ da) (covers.2 _ db) (covers.2 _ keep)
        ph qh na hs ps rs ry qy).elim
    have hsh : Key.haSh ∈ xs := by
      by_cases dh : Key.haSh ∈ xs
      · exact dh
      rcases fork _ _ firstFork dh with aa | aa <;>
        rcases fork _ _ secondFork dh with bb | bb <;>
        exact (noFour small _ _ _ _ (by decide) jh sh aa bb).elim
    intro k
    constructor
    · intro hk
      by_cases same : k = .jhaL ∨ k = .shaL ∨ k = .haSh
      · exact same
      have nd : (k :: [.jhaL,.shaL,.haSh]).Nodup := by
        apply List.nodup_cons.mpr
        exact ⟨by simpa using same, by decide⟩
      exact (noFour small _ _ _ _ nd hk jh sh hsh).elim
    · rintro (rfl | rfl | rfl) <;> assumption
  · intro same
    refine ⟨witness, ⟨upper.1, ?_⟩, witnessSize.2⟩
    intro k keep
    apply upper.2
    intro h
    exact keep ((same k).mpr (by simpa [omissions] using h))

theorem editorialMinimum : NamedMinimumClaim editorial :=
  minimum editorial (by decide) (by decide) (by decide) editorialWitness

theorem printedMinimum : NamedMinimumClaim printed :=
  minimum printed (by decide) (by decide) (by decide) printedWitness

end Panini.Project3.NamedInitial
