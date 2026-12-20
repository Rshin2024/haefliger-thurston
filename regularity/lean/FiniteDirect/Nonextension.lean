import FiniteDirect.GermBall
import FiniteDirect.ClosedFree

/-! # A nonzero homotopy group yields a genuine nonextendible sphere -/
noncomputable section
namespace FiniteDirect
open FiniteOrderTools Hur FiniteGerms
open scoped Topology

variable {X : Type} [TopologicalSpace X] {k : ℕ}

theorem vanishing_of_rim_extensions (hk : 0 < k)
    (ext : ∀ f : C(SphereGlue.Edge k,X),
       ∃ g : C(S (k+1),X), ∀ z : SphereGlue.Edge k, g z.val = f z)
    (x : X) : Subsingleton (π_ k X x) := by
  apply subsingleton_of_compress
  intro f hf
  let a : Fin (k+2) → C(S k,X) := fun i =>
    if i = 0 then f else ContinuousMap.const _ x
  have ha (i) : Based x (a i) := by
    unfold a
    split
    · exact hf
    exact fun _ _ => rfl
  obtain ⟨g,hg⟩ := ext (SphereGlue.glue ha)
  have he (i) : face i g = a i :=
    ContinuousMap.ext fun t =>
      (hg (SphereGlue.cover k (i,t))).trans (SphereGlue.eval ha i t)
  have t := trace_fill hk ha g he
  have s := trace_single ha (g:=f) (by simp [a]) (by intro i hi; simp [a,hi])
  have hc : Based x (ContinuousMap.const (S k) x) := fun _ _ => rfl
  have b := trace_based ha
  exact (Sticks.homotopic_iff hf hc).mp
    (((Sticks.homotopic_iff b hf).mpr s).symm.trans ((Sticks.homotopic_iff b hc).mpr t))

theorem nonextension [Regularity] (hk : 0 < k) (x : X)
    (hne : Nontrivial (π_ k X x)) :
    ∃ f : C(↥(Metric.sphere (0 : Model (k+1)) 1),X),
      ¬ ∃ g : C(↥(Metric.closedBall (0 : Model (k+1)) 1),X),
          ∀ z, g (sphereInclusion k z) = f z := by
  by_contra! h
  apply (not_subsingleton_iff_nontrivial.mpr hne)
  refine vanishing_of_rim_extensions hk ?_ x
  intro f
  let w := f.comp ⟨(sphereHomeo k).symm,(sphereHomeo k).symm.continuous⟩
  obtain ⟨g,hg⟩ := (extends_ball_iff w).mp (h w)
  exact ⟨g,fun z => (hg z).trans (congrArg f ((sphereHomeo k).symm_apply_apply z))⟩

end FiniteDirect
