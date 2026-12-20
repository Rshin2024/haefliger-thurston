import FiniteCritical.ComponentSubdivision
import FiniteCritical.PackInverse

/-!
# Straight paths and endpoint-preserving interpolation

Invertibility follows from the finite-order inverse theorem.
Continuity in parameters uses only the spatial jets.
-/

noncomputable section
namespace Critical.Component

open Equiv Metric
open scoped unitInterval ContDiff
open FiniteOrderTools.Rapid

variable {E T : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace T]
    {r : ℕ} {a R : ℝ} {f g : Perm E}

omit [NormedSpace ℝ E] in
theorem disp_inj (h : Pack.disp f = Pack.disp g) : f = g := by
  apply Perm.ext
  intro x
  exact sub_left_inj.mp (show f x - x = g x - x from congrFun h x)

theorem scaled_size {u : E → E} (hu : ContDiff ℝ r u)
    (hb : Size u r a) (t : ℝ) (ht : 0 ≤ t) :
    Size (t • u) r (t*a) := by
  intro x i hi
  rw [iteratedFDeriv_const_smul_apply (Calculus.lower hu hi).contDiffAt,
    norm_smul,Real.norm_of_nonneg ht]
  exact mul_le_mul_of_nonneg_left (hb _ _ hi) ht

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem realize (hr : 1 ≤ r) (ha : a < 1) {u : T → E → E} (hu : Jets r u)
    (hs : ∀ t, ∀ x ∉ closedBall (0:E) R, u t x = 0)
    (hb : ∀ t, Size (u t) r a) :
    ∃ p : T → Perm E, Family r p ∧ (∀ t, Small r R a (p t)) ∧
      ∀ t, Pack.disp (p t) = u t := by
  choose p he hf hg using fun t => Pack.small_perm hr (hu.regular t) (hb t) ha
  have hsup (t) : Shift.Supported (closedBall (0:E) R) (p t) := by
    intro x hx
    rw [Pack.perm_eq_add_disp,he,hs t x hx,add_zero]
  have heq : (fun t => (p t : E → E)) = fun t => (id : E → E) + u t := by
    funext t x
    rw [Pack.perm_eq_add_disp,he]
    rfl
  refine ⟨p,⟨⟨R,hsup⟩,?_,hg⟩,fun t => ⟨hsup t,hf t,hg t,?_⟩,he⟩
  · rw [heq]
    exact (Jets.const contDiff_id).add hu
  · change Size (Pack.disp (p t)) r a
    rw [he t]
    exact hb _

theorem straight (hr : 1 ≤ r) (ha : a < 1) (hf : Small r R a f) :
    ∃ p : Paths E r, p.val 1 = f ∧ ∀ t, Small r R a (p.val t) := by
  let u := fun t : I => (t:ℝ) • Pack.disp f
  have hu : ContDiff ℝ r (Pack.disp f) := hf.regular.sub contDiff_id
  have hj : Jets r u := (Jets.const hu).smul continuous_subtype_val
  have hs (t : I) (x : E) (hx : x ∉ closedBall (0:E) R) : u t x = 0 := by
    change (t:ℝ) • (f x - x) = 0
    rw [hf.supp _ hx,sub_self,smul_zero]
  have hb (t : I) : Size (u t) r a :=
    Calculus.size_mono (scaled_size hu hf.size _ t.property.1) le_rfl
      (mul_le_of_le_one_left hf.nonneg t.property.2)
  obtain ⟨p,hp,hsm,he⟩ := realize hr ha hj hs hb
  have h0 : p 0 = 1 := by
    apply disp_inj
    rw [he]
    change (0:ℝ) • Pack.disp f = (id:E → E) - id
    rw [zero_smul,sub_self]
  refine ⟨⟨p,h0,hp⟩,?_,hsm⟩
  change p 1 = f
  apply disp_inj
  rw [he]
  exact one_smul ℝ _

theorem small_mem (hr : 1 ≤ r) (h : Small r R a f) (ha : a < 1) :
    f ∈ component E r := by
  obtain ⟨p,hp,_⟩ := straight hr ha h
  exact ⟨p,hp⟩

end Critical.Component
