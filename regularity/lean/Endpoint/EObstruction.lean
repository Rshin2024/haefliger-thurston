import Endpoint.EComparison
import FiniteCritical.ComponentH1

/-!
# Direct tests for the next obstruction

These equivalences have no spectral premise. They identify which
vanishing tests have the same truth value in every positive codimension.
-/
noncomputable section
namespace HTEndpoint
open CategoryTheory.Limits Critical.Component FiniteTransport
open scoped Topology

/-- At a single point, testing only the next homotopy group suffices once
the lower plot homology groups have vanished. -/
theorem next_iff (n r p : ℕ) (hn : 0 < n) (hr : 2 ≤ r) (hp : 0 < p)
    (low : ∀ j : ℕ, 0 < j → j < p →
      IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) j))
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    Subsingleton (π_ (n+p) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) ↔
      IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) p) := by
  constructor
  · intro top
    have all : ∀ i : ℕ, i ≤ n+p →
        Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) := by
      intro i hi
      rcases hi.eq_or_lt with h|h
      · rwa [h]
      exact through_of_homology n r (p-1) hn hr
        (fun j hj hj' => low j hj (by omega)) x i (by omega)
    exact (through_iff_plots n r p hn hr x).mp all p hp le_rfl
  · intro top
    refine through_of_homology n r p hn hr ?_ x (n+p) le_rfl
    intro j hj hj'
    rcases hj'.eq_or_lt with h|h
    · rwa [h]
    exact low j hj h

/-- In particular, every positive finite integer order has a direct
first-degree test, including the critical order n+1. -/
theorem endpoint_iff (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    Subsingleton (π_ (n+1) (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x) ↔
      IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) 1) := by
  rcases hr.eq_or_lt with h|h
  · let _ : NeZero n := ⟨hn.ne'⟩
    have gen := HTFamily.G.Packing.fixed_general n r hr (by omega)
    have h₁ := source_H1 hr gen
    exact ⟨fun _ => h₁,fun h => one_more_of_H1 n r hn hr h x (n+1) le_rfl⟩
  exact next_iff n r 1 hn h (by decide) (fun _ _ _ => by omega) x

theorem question_iff_H1 (n r : ℕ) (hn : 0 < n) (hr : 1 ≤ r) :
    @PlainFiniteHaefliger.QuestionAt ⟨r-1⟩ n ↔
      IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) 1) := by
  let x := @PlainFiniteHaefliger.basepoint ⟨r-1⟩ n
  exact ⟨fun h => (endpoint_iff n r hn hr x).mp (h x _ le_rfl),one_more_of_H1 n r hn hr⟩

/-- The two-codimension question for any chosen positive codimension
reduces to this finite list of ordinary integral plot homology tests. -/
theorem twice_iff (n r : ℕ) (hn : 0 < n) (hr : 2 ≤ r)
    (x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n) :
    (∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ↔
      ∀ j : ℕ, 0 < j → j ≤ n →
        IsZero ((source (E n) r).homology (ModuleCat.of ℤ ℤ) j) := by
  rw [two_mul]
  exact through_iff_plots n r n hn hr x

end HTEndpoint
