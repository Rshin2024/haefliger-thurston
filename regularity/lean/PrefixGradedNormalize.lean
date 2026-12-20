import PrefixGradedEvaluation
/-!
# Packing and unpacking the normalized time polynomial

The ordinary degree j is the field grade j+1. The polynomial is
truncated only at the end, so its products use ordinary multiplication.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {N m a : ℕ} {s : Parameters P ι N}
  {U : V P ι}

def truncation (m : ℕ) (f : Poly P ι) :=
  ∑ j ∈ range m, C (f.coeff j) * X^j

def short (m : ℕ) (U : V P ι) : V P ι := fun i => truncation m (U i)

omit [DecidableEq ι] in
lemma trunc_coeff (m : ℕ) (f : Poly P ι) (j : ℕ) :
    (truncation m f).coeff j = if j < m then f.coeff j else 0 := by
  simp only [truncation,finsetSum_coeff,coeff_C_mul_X_pow,Finset.sum_ite_eq,mem_range]

omit [DecidableEq ι] in
lemma trunc_close (m : ℕ) (U : V P ι) : Evaluation.Close X m (short m U) U := by
  intro i;rw [Evaluation.Cong,X_pow_dvd_iff]
  intro j hj
  rw [short,coeff_sub,trunc_coeff,ite_eq_left hj,sub_self]

omit [DecidableEq ι] in
lemma Vector.short (h : Vector s a U) (m : ℕ) : Vector s a (Graded.short m U) := by
  intro i j
  rw [Graded.short,trunc_coeff]
  split
  · exact h i j
  · exact Family.zero _ _

def assemble (U : V P ι) (p : P) (a : ℕ) (x : Space ι) : Space ι :=
  WithLp.toLp 2 (fun i => value x ((U i).coeff (a-1) p))

def unpack (m : ℕ) (U : V P ι) (p : P) : Jet ι := fun a =>
  if a ∈ Ico 1 m then assemble U p a else 0

def active (s : Parameters P ι N) (U : V P ι) (p : P) :=
  s.t p • Evaluation.vector ((evaluate s p).hom ∘ U)

lemma active_component (s : Parameters P ι N) (U : V P ι) (p : P) (x : Space ι) (i : ι) :
    active s U p x i = s.t p * read s (U i) p x := by
  rw [active,Pi.smul_apply,PiLp.smul_apply,Evaluation.vector_value];rfl

lemma read_truncation (s : Parameters P ι N) (m : ℕ) (f : Poly P ι) (p : P) (x : Space ι) :
    read s (truncation m f) p x = ∑ j ∈ range m, s.t p ^ j * value x (f.coeff j p) := by
  rw [read,truncation,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow,eval_C,eval_X,map_mul,map_pow,Evaluation.value_K,mul_comm]

theorem total_unpack (s : Parameters P ι N) (U : V P ι) (p : P) :
    total (s.t p) N (unpack N U p) = active s (short (N-1) U) p := by
  funext x;ext i
  rw [active_component,short,read_truncation,Finset.mul_sum,total,Finset.sum_apply,
    sum_Ico_eq_sum_range]
  change EuclideanSpace.proj (𝕜:=ℝ) i _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl;intro j hj
  have h : 1+j ∈ Ico 1 N := mem_Ico.mpr (by rw [mem_range] at hj;omega)
  rw [Pi.smul_apply,map_smul,smul_eq_mul,unpack,ite_eq_left h,pow_add,pow_one,mul_assoc]
  change _ * (_ * value x ((U i).coeff (1+j-1) p)) = _
  rw [show 1+j-1=j by omega]

omit [DecidableEq ι] in
lemma assemble_col (U : V P ι) (p : P) (a : ℕ) (i : ι) :
    col (assemble U p a) i = lift ((U i).coeff (a-1) p) := rfl

omit [DecidableEq ι] in
lemma assemble_smooth (U : V P ι) (p : P) (a : ℕ) : ContDiff ℝ ∞ (assemble U p a) :=
  contDiff_euclidean.mpr fun i => Smooth.smooth ((U i).coeff (a-1) p)

namespace Vector
variable (u : Vector s 1 U)
include u

omit [DecidableEq ι] in
lemma assemble_regular (p : P) (a : ℕ) : Regular (assemble U p a) := by
  refine ⟨assemble_smooth U p a,fun v x => ?_⟩
  ext i
  obtain ⟨_,_,h⟩ := u i (a-1)
  exact (h p).per v x

omit [DecidableEq ι] in
lemma unpack_regular (p : P) (a : ℕ) : Regular (unpack N U p a) := by
  rw [unpack]
  split
  · exact u.assemble_regular p a
  · exact Regular.zero ι

omit [DecidableEq ι] in
lemma unpack_fixed (p : P) (a : ℕ) (v : Space ι) (hv : v ∈ s.sym p) :
    Torus.Invariant v (unpack N U p a) := by
  rw [unpack]
  split
  · intro x;ext i
    obtain ⟨_,_,h⟩ := u i (a-1)
    exact (h p).fixed v hv x
  · exact fun _ => rfl

omit [DecidableEq ι] in
theorem effective :
    ∃ B, Cost s B ∧ ∀ p, Effective (s.t p) (s.H p) (s.h p) (B p) N (unpack N U p) := by
  let S := (univ : Finset ι) ×ˢ (Ico 1 N)
  let Q := fun (q : ι × ℕ) (B : P → ℝ) =>
    ∀ p, Piece s p q.2 (B p) ((U q.1).coeff (q.2-1) p)
  have h (q : ι × ℕ) (hq : q ∈ S) : ∃ B, Cost s B ∧ Q q B := by
    have e := (mem_Ico.mp (mem_product.mp hq).2).1
    obtain ⟨B,hB,hb⟩ := u q.1 (q.2-1)
    rw [Nat.sub_add_cancel e] at hb
    exact ⟨_,hB,hb⟩
  obtain ⟨B,hB,hb⟩ := Cost.common S h
    (fun _ _ _ _ he hle p => (he p).enlarge (hle p))
  refine ⟨B,hB,fun p => ⟨fun a _ => u.unpack_regular p a,fun i a ha => ?_⟩⟩
  rw [table,unpack,ite_eq_left ha]
  exact (hb (i,a) (mem_product.mpr ⟨mem_univ _,ha⟩) p).cut

lemma active_regular (p : P) : Regular (active s U p) := by
  refine ⟨(contDiff_const (c:=s.t p)).smul (Evaluation.vector_smooth _),?_⟩
  intro v x
  ext i
  rw [active_component,active_component,read_formula,read_formula]
  apply congrArg (fun a => s.t p * a)
  apply Finset.sum_congr rfl;intro j _
  obtain ⟨_,_,hj⟩ := u i j
  exact congrArg (fun a => s.t p ^ j * a) ((hj p).per v x)

end Vector
end HaefligerThurston.Prefix.Graded
