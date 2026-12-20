import FirstOrder.LTemplateData
import FiniteCritical.PackInverse

/-!
# Restriction of spacetime permutations to each time slice

The small perturbation is inverted on the entire product. Since the
first component is fixed, both directions preserve every time slice.
-/
noncomputable section
namespace HTFirst.Local

open FiniteTransport Filter Equiv FiniteOrderTools
open scoped ContDiff

namespace Spacetime

variable {n : ℕ} {I : Type}

/-- Time is a parameter, and only the spatial component is displaced. -/
def lift (u : Field n) : ℝ × E n → ℝ × E n := fun p => (0,u p)

theorem exists_perm (u : Field n) (h : ContDiff ℝ 1 u)
    (hs : Rapid.Size (lift u) 1 (1/2)) :
    ∃ T : Perm (ℝ × E n), Critical.Pack.disp T = lift u ∧
      ContDiff ℝ 1 (T : ℝ × E n → ℝ × E n) ∧
      ContDiff ℝ 1 (T.symm : ℝ × E n → ℝ × E n) := by
  have hu : ContDiff ℝ (1:ℕ) (lift u) := by
    rw [Nat.cast_one]
    exact contDiff_const.prodMk h
  obtain ⟨T,e,hT,hI⟩ := Critical.Pack.small_perm (r:=1) le_rfl hu hs (by norm_num)
  rw [Nat.cast_one] at hT hI
  exact ⟨T,e,hT,hI⟩

variable {u : Field n} {T : Perm (ℝ × E n)}

theorem fst (h : Critical.Pack.disp T = lift u) (p : ℝ × E n) :
    (T p).1 = p.1 := by
  rw [Critical.Pack.perm_eq_add_disp T p,h]
  exact add_zero _

theorem inv_fst (h : Critical.Pack.disp T = lift u) (p : ℝ × E n) :
    (T.symm p).1 = p.1 := by
  have he := fst h (T.symm p)
  rw [T.apply_symm_apply] at he
  exact he.symm

def slice (h : Critical.Pack.disp T = lift u) (t : ℝ) : Perm (E n) where
  toFun x := (T (t,x)).2
  invFun x := (T.symm (t,x)).2
  left_inv x := by
    have he : (t,(T (t,x)).2) = T (t,x) := Prod.ext (fst h (t,x)).symm rfl
    change (T.symm (t,(T (t,x)).2)).2 = x
    rw [he, T.symm_apply_apply]
  right_inv x := by
    have he : (t,(T.symm (t,x)).2) = T.symm (t,x) := Prod.ext (inv_fst h (t,x)).symm rfl
    change (T (t,(T.symm (t,x)).2)).2 = x
    rw [he, T.apply_symm_apply]

theorem slice_apply (h : Critical.Pack.disp T = lift u) (t : ℝ) (x : E n) :
    slice h t x = x + u (t,x) := by
  change (T (t,x)).2 = _
  rw [Critical.Pack.perm_eq_add_disp T (t,x), h]
  rfl

/-- The small displacement estimate on inverse jets is used on the
cofinite part where its threshold is met. -/
theorem inverse_decays (P : I → Perm (ℝ × E n))
    (hP : ∀ i, ContDiff ℝ 1 (P i : ℝ × E n → ℝ × E n))
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ i in cofinite, Rapid.Size (Critical.Pack.disp (P i)) 1 ε)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in cofinite, Rapid.Size (Critical.Pack.disp (P i)⁻¹) 1 ε := by
  let C := 2 * Critical.Calculus.cost 1
  have hC : 0 < C :=
    mul_pos (by norm_num) (zero_lt_one.trans_le (Critical.Calculus.cost_ge 1))
  let δ := min 1 ε / C
  have hδ : 0 < δ := div_pos (lt_min zero_lt_one hε) hC
  have he : 2 * Critical.Calculus.cost 1 * δ = min 1 ε := mul_div_cancel₀ _ hC.ne'
  filter_upwards [hsmall δ hδ] with i hi
  have hd : ContDiff ℝ (1:ℕ) (P i : ℝ × E n → ℝ × E n) := by
    simpa only [Nat.cast_one] using hP i
  exact Critical.Calculus.size_mono
    (Critical.Pack.inv_bound (r:=1) le_rfl hd hi (he.le.trans (min_le_left _ _)))
    le_rfl (he.le.trans (min_le_right _ _))

end Spacetime
end HTFirst.Local
