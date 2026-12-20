import PrefixGradedLaw
/-!
# From a formal congruence to uniform estimates on the actual family

Only the finite support of the polynomial and the bounds of its
coefficients are needed. The actual clock can vary arbitrarily.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset
open scoped Topology ContDiff
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {N a m : ℕ} {s : Parameters P ι N}
  {f g : Poly P ι}

def atIndex (ι : Type) [Fintype ι] [DecidableEq ι] (p : P) :
    Evaluation.DiffMap (source P ι) (Smooth.chart ι) where
  hom := Pi.evalRingHom _ p
  d _ _ := rfl
  coord _ := rfl

def evaluate (s : Parameters P ι N) (p : P) :
    Evaluation.DiffMap (formal P ι) (Smooth.chart ι) :=
  Evaluation.Poly.extend (atIndex ι p) (Evaluation.K_flat (s.t p))

def read (s : Parameters P ι N) (f : Poly P ι) (p : P) (x : Space ι) :=
  value x ((evaluate s p).hom f)

lemma eval_C (s : Parameters P ι N) (p : P) (c : Coeff P ι) :
    (evaluate s p).hom (C c) = c p :=
  Evaluation.Poly.extend_C _ _ _

lemma eval_X (s : Parameters P ι N) (p : P) :
    (evaluate s p).hom X = Evaluation.K ι (s.t p) :=
  Evaluation.Poly.extend_X _ _

lemma read_formula (s : Parameters P ι N) (u : Poly P ι) (p : P) (x : Space ι) :
    read s u p x = ∑ j ∈ u.support, (s.t p)^j * value x (u.coeff j p) := by
  unfold read
  conv_lhs => rw [u.as_sum_support_C_mul_X_pow]
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul,map_pow,eval_C,eval_X,map_mul,map_pow,Evaluation.value_K,mul_comm]

theorem Good.divisible (h : Good s a f) (hf : X^m ∣ f) :
    ∃ B, Cost s B ∧ ∀ p x, |read s f p x| ≤ s.t p ^ m * B p := by
  choose v hv hw using fun j => (h j).sup
  refine ⟨_,Cost.sum f.support (fun j _ => hv j),fun p x => ?_⟩
  rw [read_formula,Finset.mul_sum]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum;intro j hj
  have he : m ≤ j := le_of_not_gt fun e => (Polynomial.mem_support_iff.mp hj)
    (X_pow_dvd_iff.mp hf j e)
  rw [abs_mul,abs_of_pos (pow_pos (s.pos p) _)]
  exact mul_le_mul (pow_le_pow_of_le_one (s.pos p).le (s.unit p) he)
    (hw j p x) (abs_nonneg _) (pow_nonneg (s.pos p).le _)

theorem Good.bound (h : Good s a f) :
    ∃ B, Cost s B ∧ ∀ p x, |read s f p x| ≤ B p := by
  simpa only [pow_zero,one_mul] using h.divisible (m:=0) (by simp)

theorem Good.compare (h : Good s a f) (v : Good s a g) (e : Evaluation.Cong X m f g) :
    ∃ B, Cost s B ∧ ∀ p x, |read s f p x - read s g p x| ≤ s.t p ^ m * B p := by
  obtain ⟨B,hB,hb⟩ := (h.sub v).divisible (m:=m) e
  exact ⟨B,hB,fun p x => by simpa only [read,map_sub] using hb p x⟩

lemma read_taylor (s : Parameters P ι N) (U : V P ι) (f : Poly P ι)
    (k : ℕ) (p : P) (x : Space ι) :
    read s (Evaluation.taylor (formal P ι) X k U f) p x =
      value x (Evaluation.taylor (Smooth.chart ι) (Evaluation.K ι (s.t p)) k
        ((evaluate s p).hom ∘ U) ((evaluate s p).hom f)) := by
  rw [read,(evaluate s p).taylor_map,eval_X]

lemma read_op (s : Parameters P ι N) (U : V P ι) (f : Poly P ι)
    (k : ℕ) (p : P) (x : Space ι) :
    read s (Evaluation.op (formal P ι) U k f) p x =
      value x (Evaluation.op (Smooth.chart ι) ((evaluate s p).hom ∘ U) k
        ((evaluate s p).hom f)) := by
  rw [read,(evaluate s p).op_map]

lemma read_displacement (s : Parameters P ι N) (U : V P ι) (n : ℕ)
    (p : P) (x : Space ι) (i : ι) :
    read s (Evaluation.taylor (formal P ι) X (n+2) U ((formal P ι).coord i)) p x =
      x i + s.t p * read s (delta n U i) p x := by
  rw [Evaluation.coordinate,read,map_add,map_mul,eval_X,(evaluate s p).coord,
    map_add,map_mul,Evaluation.value_K]
  rfl

end HaefligerThurston.Prefix.Graded
