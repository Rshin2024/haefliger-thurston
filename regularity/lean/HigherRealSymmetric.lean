import HigherRealAction
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# The real symmetric tensor model

Represent a polynomial by an array of coefficients on ordered words, then
evaluate with the same argument for every occurrence of a column. The
orthogonal complement of arrays representing the zero polynomial is the
symmetric space. This definition avoids a choice of normalization of orbit
sums and allows arbitrary repetitions of a column.
-/

noncomputable section
namespace HaefligerThurston.HigherReal
open Matrix

variable {A D L J : Type} [Fintype D]

omit [Fintype D] in
lemma dot_self_zero {B : Type} [Fintype B] {v : B → ℝ} (h : v ⬝ᵥ v = 0) : v = 0 := by
  funext b
  have hz := (Finset.sum_eq_zero_iff_of_nonneg
    (s:=Finset.univ) (f:=fun j => v j * v j) (fun j _ => mul_self_nonneg _)).mp h b (Finset.mem_univ _)
  exact mul_self_eq_zero.mp hz

namespace Profile
variable [Fintype A] (p : Profile A L J)

/-- Tensor obtained from one argument per column. -/
def probe (y : L → D → ℝ) (i : A → D) : ℝ := ∏ a, y (p.col a) (i a)

variable [DecidableEq A]

def invisible (v : (A → D) → ℝ) : Prop := ∀ y : L → D → ℝ, p.probe y ⬝ᵥ v = 0

/-- The symmetric subspace in the ordinary Euclidean pairing. -/
def symmetric (D : Type) [Fintype D] : Submodule ℝ ((A → D) → ℝ) where
  carrier := {v | ∀ w, p.invisible w → v ⬝ᵥ w = 0}
  add_mem' := fun hx hy w hw => by rw [add_dotProduct,hx w hw,hy w hw,zero_add]
  zero_mem' := fun w _ => zero_dotProduct w
  smul_mem' := fun c _ hx w hw => by rw [smul_dotProduct,hx w hw,smul_zero]

lemma probe_symmetric (y : L → D → ℝ) : p.probe y ∈ p.symmetric D :=
  fun _ hw => hw y

lemma separate {v : (A → D) → ℝ} (hv : v ∈ p.symmetric D) (hw : p.invisible v) :
    v = 0 := dot_self_zero (hv v hw)

lemma probe_continuous
    (v : (A → D) → ℝ) : Continuous (fun y => p.probe y ⬝ᵥ v) := by
  unfold dotProduct probe
  fun_prop

variable [DecidableEq D] [DecidableEq J]

omit [DecidableEq J] in
lemma pos_probe (a : A) (X : Matrix D D ℝ) (y : L → D → ℝ) (i : A → D) :
    (atPos a X *ᵥ p.probe y) i =
    (∏ b ∈ Finset.univ.erase a, y (p.col b) (i b)) * (X *ᵥ y (p.col a)) (i a) := by
  have step (k : D) : p.probe y (Function.update i a k) =
      (∏ b ∈ Finset.univ.erase a, y (p.col b) (i b)) * y (p.col a) k := by
    unfold probe
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a),Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun b hb => by rw [Function.update_of_ne (Finset.mem_erase.mp hb).1]
  rw [pos_apply]
  simp only [step,mulVec,dotProduct,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Product rule for each word. The transpose is necessary since the
comparison will be by pairing with coefficient vectors. -/
lemma probe_deriv (s : Finset (Option J)) (X : Matrix D D ℝ) (y : ℝ → L → D → ℝ)
    (t : ℝ) (hy : ∀ l k, HasDerivAt (fun u => y u l k)
      (((p.localFrame s X l)ᵀ *ᵥ y t l) k) t) (i : A → D) :
    HasDerivAt (fun u => p.probe (y u) i) (((p.raw s X)ᵀ *ᵥ p.probe (y t)) i) t := by
  have e := HasDerivAt.fun_finsetProd (u:=Finset.univ)
    (f:=fun a u => y u (p.col a) (i a))
    (f':=fun a => ((p.localFrame s X (p.col a))ᵀ *ᵥ y t (p.col a)) (i a))
    (fun a _ => hy (p.col a) (i a))
  refine e.congr_deriv ?_
  simp only [raw,LinearMap.comp_apply,transpose_sum,←pos_transpose,tensor,LinearMap.coe_mk,
    AddHom.coe_mk,Matrix.sum_mulVec,Finset.sum_apply,pos_probe,smul_eq_mul]

lemma pairing_deriv (s : Finset (Option J)) (X : Matrix D D ℝ) (y : ℝ → L → D → ℝ)
    (t : ℝ) (hy : ∀ l k, HasDerivAt (fun u => y u l k)
      (((p.localFrame s X l)ᵀ *ᵥ y t l) k) t) (v : (A → D) → ℝ) :
    HasDerivAt (fun u => p.probe (y u) ⬝ᵥ v) (p.probe (y t) ⬝ᵥ (p.raw s X *ᵥ v)) t := by
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose]
  exact HasDerivAt.fun_sum (u:=Finset.univ)
    (A:=fun i u => p.probe (y u) i * v i)
    (A':=fun i => (((p.raw s X)ᵀ *ᵥ p.probe (y t)) i) * v i)
    (fun i _ => (p.probe_deriv s X y t hy i).mul_const _)

/-- A zero polynomial remains zero under the displayed tensor action. -/
lemma invisible_raw (s : Finset (Option J)) (X : Matrix D D ℝ)
    {v : (A → D) → ℝ} (hv : p.invisible v) : p.invisible (p.raw s X *ᵥ v) := by
  intro y
  let q := fun u : ℝ => fun l k => y l k + u * ((p.localFrame s X l)ᵀ *ᵥ y l) k
  have h0 : q 0 = y := by funext l k;simp [q]
  have hd := p.pairing_deriv s X q 0 (fun l k => by
    rw [h0]
    simpa only [one_mul,q] using (((hasDerivAt_id' (0:ℝ)).mul_const
      (((p.localFrame s X l)ᵀ *ᵥ y l) k)).const_add (y l k))) v
  rw [h0,show (fun u => p.probe (q u) ⬝ᵥ v) = (fun _ => 0) from funext fun _ => hv _] at hd
  exact hd.unique (hasDerivAt_const _ _)

lemma symmetric_raw (s : Finset (Option J)) (X : Matrix D D ℝ)
    {v : (A → D) → ℝ} (hv : v ∈ p.symmetric D) : p.raw s X *ᵥ v ∈ p.symmetric D := by
  intro w hw
  rw [dotProduct_comm,Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,
    ←raw_transpose,dotProduct_comm]
  exact hv _ (p.invisible_raw s Xᵀ hw)

lemma symmetric_act (s : Finset (Option J)) (X : Matrix D D ℝ)
    {v : (A → D) → ℝ} (hv : v ∈ p.symmetric D) : p.act s X *ᵥ v ∈ p.symmetric D := by
  rw [act_apply,sub_mulVec,smul_mulVec,one_mulVec]
  exact (p.symmetric D).sub_mem (p.symmetric_raw s X hv) ((p.symmetric D).smul_mem _ hv)

end Profile
end HaefligerThurston.HigherReal
