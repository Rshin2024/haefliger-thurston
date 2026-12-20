import FiniteCritical.Control
import FiniteCritical.WordSmall
import Mathlib.Tactic.Module

/-!
# Algebra and jets of a finite translation track

Only the values on the translated support matter. Along the track,
conjugation by a power has exactly the same effect as a translation.
-/

noncomputable section
namespace Critical.Word

open Equiv Metric Set
open Critical.Shift
open scoped ContDiff

section Support

variable {X : Type*} {S D : Set X} {f g T U : Perm X}

theorem commute_supported (hf : Supported S f) (hg : Supported D g)
    (hd : Disjoint S D) : Commute f g := by
  apply Perm.ext
  intro x
  rw [Perm.mul_apply,Perm.mul_apply]
  by_cases hx : x ∈ S
  · rw [hg x (Set.disjoint_left.mp hd hx),hg (f x) (Set.disjoint_left.mp hd (hf.maps hx))]
  · have h' : g x ∉ S := by
      by_cases he : x ∈ D
      · exact Set.disjoint_left.mp hd.symm (hg.maps he)
      · rwa [hg _ he]
    rw [hf _ hx,hf _ h']

theorem conj_supported (hf : Supported S f) (T : Perm X) :
    Supported (T '' S) (T*f*T⁻¹) := by
  intro x hx
  have h : T⁻¹ x ∉ S := fun e => hx ⟨_,e,T.apply_symm_apply x⟩
  rw [Perm.mul_apply,Perm.mul_apply,hf _ h]
  exact T.apply_symm_apply x

theorem displacer_commute (hd : Disjoint (T '' S) S)
    (hf : Supported S f) (hg : Supported S g) : Commute (T*f⁻¹*T⁻¹) g :=
  commute_supported (conj_supported hf.inv T) hg hd

theorem conj_eq_on (hf : Supported S f) (h : ∀ x ∈ S, T x = U x) :
    T*f*T⁻¹ = U*f*U⁻¹ := by
  have hfix : Supported Sᶜ (U⁻¹*T) := by
    intro x hx
    have hm : x ∈ S := not_not.mp hx
    rw [Perm.mul_apply,h x hm]
    exact U.symm_apply_apply x
  have hc := commute_supported hfix hf disjoint_compl_left
  calc
    _ = U*((U⁻¹*T)*f)*T⁻¹ := by simp [mul_assoc]
    _ = _ := by rw [hc.eq]; simp [mul_assoc]

end Support

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R a : ℝ} {v : E} {m j r : ℕ} {t f : Perm E}

def translate (v : E) : Perm E where
  toFun x := x + v
  invFun x := x - v
  left_inv x := add_sub_cancel_right x v
  right_inv x := sub_add_cancel x v

theorem translate_small (hf : Small r R a f) (v : E) :
    Small r (R + ‖v‖) a (translate v * f * (translate v)⁻¹) := by
  have h₁ : ContDiff ℝ r (translate v : E → E) := contDiff_id.add contDiff_const
  have h₂ : ContDiff ℝ r ((translate v).symm : E → E) := contDiff_id.sub contDiff_const
  refine ⟨(conj_supported hf.supp _).mono ?_, (h₁.comp hf.regular).comp h₂,
    h₁.comp (hf.back.comp h₂), ?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    exact mem_closedBall_zero_iff.mpr ((norm_add_le x v).trans
      (add_le_add_left (mem_closedBall_zero_iff.mp hx) _))
  · have eq : ((translate v * f * (translate v)⁻¹ : Perm E) : E → E) - id =
        fun x => (((f : E → E) - (id : E → E)) : E → E) (x - v) := by
      funext x
      change f (x-v) + v - x = f (x-v) - (x-v)
      abel
    rw [eq]
    intro x k hk
    rw [iteratedFDeriv_comp_sub (𝕜:=ℝ) (f:=(f : E → E) - id) k v x]
    exact hf.size _ _ hk

/-- The inverse step moves a point by v/m throughout the needed region.
Consequently the full positive power displaces the original ball. -/
structure Travel (R : ℝ) (v : E) (m : ℕ) (t : Perm E) : Prop where
  pos : 0 < m
  far : 2*R < ‖v‖
  step : ∀ x ∈ closedBall (0:E) (R + ‖v‖), t⁻¹ x = x + (m:ℝ)⁻¹ • v

def offset (v : E) (m j : ℕ) : E := (j:ℝ) • ((m:ℝ)⁻¹ • v)

theorem offset_le (v : E) (hm : 0 < m) (hj : j ≤ m) : ‖offset v m j‖ ≤ ‖v‖ := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hj' : (j:ℝ) ≤ m := by exact_mod_cast hj
  rw [offset,smul_smul,← div_eq_mul_inv,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hm').mpr hj')

theorem Travel.act (h : Travel R v m t) (hj : j ≤ m)
    (x : E) (hx : x ∈ closedBall (0:E) R) :
    (t⁻¹ ^ j) x = x + offset v m j := by
  induction j with
  | zero => simp [offset]
  | succ j ih =>
    have hl := Nat.le_of_succ_le hj
    have he : x + offset v m j ∈ closedBall (0:E) (R + ‖v‖) :=
      mem_closedBall_zero_iff.mpr ((norm_add_le _ _).trans
        (add_le_add (mem_closedBall_zero_iff.mp hx) (offset_le v h.pos hl)))
    rw [pow_succ', Perm.mul_apply, ih hl, h.step _ he]
    simp [offset,add_smul,add_assoc]

theorem Travel.disjoint (h : Travel R v m t) :
    Disjoint ((t^m : Perm E) '' closedBall (0:E) R) (closedBall (0:E) R) := by
  rw [Set.disjoint_left]
  rintro y ⟨x,hx,hxy⟩ hy
  have hv := h.act (le_refl m) y hy
  have hp : (m:ℝ) ≠ 0 := by exact_mod_cast h.pos.ne'
  have he : offset v m m = v := by simp [offset,smul_smul,hp]
  have hi : (t⁻¹ ^ m) y = x := by rw [inv_pow,← hxy]; exact (t^m).symm_apply_apply _
  rw [hi,he] at hv
  have bad : ‖v‖ ≤ 2*R := by
    calc
      _ = ‖x-y‖ := by rw [hv,add_sub_cancel_left]
      _ ≤ ‖x‖ + ‖y‖ := norm_sub_le _ _
      _ ≤ R + R := add_le_add (mem_closedBall_zero_iff.mp hx) (mem_closedBall_zero_iff.mp hy)
      _ = _ := (two_mul _).symm
  exact h.far.not_ge bad

theorem Travel.comm (h : Travel R v m t) (f g : Perm E)
    (hf : Supported (closedBall (0:E) R) f) (hg : Supported (closedBall (0:E) R) g) :
    Commute (t^m * f⁻¹ * (t^m)⁻¹) g :=
  displacer_commute h.disjoint hf hg

theorem Travel.orbit_small (h : Travel R v m t) (hf : Small r R a f) (hj : j ≤ m) :
    Small r (R + ‖v‖ + 1) a (orbit t⁻¹ f j) := by
  have he : orbit t⁻¹ f j = translate (offset v m j) * f * (translate (offset v m j))⁻¹ :=
    conj_eq_on hf.supp (h.act hj)
  rw [he]
  exact (translate_small hf _).mono
    ((add_le_add_right (offset_le v h.pos hj) R).trans (le_add_of_nonneg_right zero_le_one)) le_rfl

end Critical.Word
