import Orbit.GBase
import Disproof.GMany
import Endpoint.EComparison
import Gap.Answer

/-! # Transport nonvanishing forces failure at every basepoint -/
noncomputable section
namespace HTOrbit.G
open FiniteOrderTools.Strip HTNegative.Reverse
open scoped Topology

private theorem cannot_fill {X : Obj} {m : ℕ} (h : ManyCycles X m) :
    ¬ Acyclic X (m+1) := by
  obtain ⟨z,hz,hi⟩ := h
  let b : ℕ → Bool := fun _ => false
  intro hv
  obtain ⟨w,hw⟩ := hv m le_rfl (z b) (hz b)
  apply hi 1 (fun _ => b) (Function.injective_of_subsingleton _) (fun _ => 1) 0 one_ne_zero w
  simpa using hw

theorem failure {d : Shape} (h : ManyCycles (joint d) (d.p-1)) (x : Space d) :
    ∃ i : ℕ, d.n+1 < i ∧ i ≤ 2*d.n ∧ Nontrivial (π_ i (Space d) x) := by
  let _ := reg d
  by_contra neg
  have vanish : ∀ i : ℕ, i ≤ d.n + d.n → Subsingleton (π_ i (Space d) x) := by
    intro i hi
    by_cases low : i ≤ d.n+1
    · exact FinitePerfect.connectivity d.n (d.d+1) d.hn (Nat.succ_pos _) x i low
    exact not_nontrivial_iff_subsingleton.mp
      (fun e => neg ⟨i,by omega,by omega,e⟩)
  have ac := (HTEndpoint.through_iff_joint d.n d.n d.hn x).mp vanish
  apply cannot_fill h
  rw [Nat.sub_add_cancel d.hn]
  exact ac

#print axioms failure
end HTOrbit.G
