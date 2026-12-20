import FiniteDirect.ClosedFill

/-! Free nullhomotopies of sphere maps give based vanishing.
The sphere has been realized as the boundary of the next simplex. -/
noncomputable section
namespace FiniteOrderTools.Closed
open scoped Topology unitInterval
open Hur
variable {k n : ℕ} {X : Type} [TopologicalSpace X] {x : X}

theorem low (hk : 0 < k)
    (h : ∀ f : C(Boundary k,X), ∃ H : C(I × Boundary k,X),
      (∀ z, H (0,z) = x) ∧ ∀ z, H (1,z) = f z) :
    Subsingleton (π_ k X x) := by
  apply subsingleton_of_compress
  intro f hf
  let a : Fin (k+2) → C(S k,X) := fun i =>
    if i = 0 then f else ContinuousMap.const _ x
  have ha (i) : Based x (a i) := by
    unfold a
    split
    · exact hf
    exact fun _ _ => rfl
  obtain ⟨H,h₀,h₁⟩ := h (SphereGlue.glue ha)
  obtain ⟨g,hg⟩ := Extension.exists_extension _ H h₀ h₁
  have he (i) : face i g = a i :=
    ContinuousMap.ext fun t =>
      (hg (SphereGlue.cover k (i,t))).trans (SphereGlue.eval ha i t)
  have t := trace_fill hk ha g he
  have s := trace_single ha (g:=f) (by simp [a]) (by intro i hi; simp [a,hi])
  have hc : Based x (ContinuousMap.const (S k) x) := fun _ _ => rfl
  have b := trace_based ha
  exact (Sticks.homotopic_iff hf hc).mp
    (((Sticks.homotopic_iff b hf).mpr s).symm.trans ((Sticks.homotopic_iff b hc).mpr t))

end FiniteOrderTools.Closed
