import FiniteCritical.LineIsotopy
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Transport of compact isotopies through linear isometric coordinates

The last map identifies the full subgroup of permutations of ℝ with the
compact-isotopy component on the one-coordinate Euclidean space.
-/

noncomputable section
namespace Critical.Line

open Equiv Metric Set Component
open scoped ContDiff unitInterval

variable {r : ℕ} {E F T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace T]

def axis : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun x := EuclideanSpace.single 0 x
  invFun y := y 0
  left_inv x := by simp
  right_inv y := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  map_add' x y := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  map_smul' c x := by
    ext i
    rw [Subsingleton.elim i 0]
    simp
  norm_map' x := by simp

@[simp] theorem axis_apply (x : ℝ) : axis x 0 = x := by
  change EuclideanSpace.single 0 x (0 : Fin 1) = x
  simp

@[simp] theorem axis_symm_apply (x : EuclideanSpace ℝ (Fin 1)) : axis.symm x = x 0 := rfl

theorem changeFamily (e : E ≃ₗᵢ[ℝ] F) {p : T → Perm E} (hp : Family r p) :
    Family r (fun t => e.toEquiv.permCongrHom (p t)) := by
  obtain ⟨R,hR⟩ := hp.support
  have he : ContDiff ℝ r (e : E → F) := e.toContinuousLinearEquiv.contDiff
  have hi : ContDiff ℝ r (e.symm : F → E) := e.symm.toContinuousLinearEquiv.contDiff
  refine ⟨⟨R,?_⟩,(Jets.const he).comp (hp.jets.comp (Jets.const hi)),?_⟩
  · intro t y hy
    have h : e.symm y ∉ closedBall (0:E) R := by
      rwa [mem_closedBall_zero_iff,e.symm.norm_map,← mem_closedBall_zero_iff]
    change e (p t (e.symm y)) = y
    rw [hR _ _ h,e.apply_symm_apply]
  · intro t
    exact he.comp ((hp.back t).comp hi)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem changeComponent (e : E ≃ₗᵢ[ℝ] F) {g : Perm E} (hg : g ∈ component E r) :
    e.toEquiv.permCongrHom g ∈ component F r := by
  obtain ⟨p,h₀,hp,h₁⟩ := (mem_component_iff _).mp hg
  refine (mem_component_iff _).mpr ⟨_,?_,changeFamily e hp,?_⟩
  · rw [h₀,map_one]
  · rw [h₁]

def coordinateEquiv (r : ℕ) (e : E ≃ₗᵢ[ℝ] F) : component E r ≃* component F r where
  toFun g := ⟨_,changeComponent e g.property⟩
  invFun g := ⟨_,changeComponent e.symm g.property⟩
  left_inv g := Subtype.ext (e.toEquiv.permCongrHom.symm_apply_apply g.val)
  right_inv g := Subtype.ext (e.toEquiv.permCongrHom.apply_symm_apply g.val)
  map_mul' g h := Subtype.ext (map_mul e.toEquiv.permCongrHom g.val h.val)

def realEquiv (hr : 1 ≤ r) : compactGroup r ≃* component (EuclideanSpace ℝ (Fin 1)) r :=
  (MulEquiv.subgroupCongr (group_eq_component hr)).trans (coordinateEquiv r axis)

theorem realEquiv_apply (hr : 1 ≤ r) (g : compactGroup r)
    (z : EuclideanSpace ℝ (Fin 1)) :
    (realEquiv hr g).val z = axis (g.val (z 0)) := rfl

end Critical.Line
