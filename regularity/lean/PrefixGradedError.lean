import PrefixGradedInput
/-!
# Uniform scalar and vector errors along arbitrary points

A scalar estimate can be inserted along any actual maps. There is no
regularity assumption on the maps chosen as evaluation points.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {P ι : Type} [Fintype ι] [DecidableEq ι] {N a m : ℕ} {s : Parameters P ι N}

abbrev Plot (P ι : Type) [Fintype ι] := P → Space ι → ℝ

def Within (s : Parameters P ι N) (m : ℕ) (f g : Plot P ι) :=
  ∃ B, Cost s B ∧ ∀ p x, |f p x - g p x| ≤ s.t p ^ m * B p

namespace Within
variable {f g k l : Plot P ι}

omit [DecidableEq ι] in
lemma refl (s : Parameters P ι N) (m : ℕ) (f : Plot P ι) : Within s m f f :=
  ⟨_,Cost.const s (le_refl 0),fun _ _ => by rw [sub_self,abs_zero,mul_zero]⟩

omit [DecidableEq ι] in
lemma symm (h : Within s m f g) : Within s m g f := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,fun p x => by rw [abs_sub_comm];exact h p x⟩

omit [DecidableEq ι] in
lemma trans (h : Within s m f g) (e : Within s m g k) : Within s m f k := by
  obtain ⟨B,hB,h⟩ := h;obtain ⟨A,hA,e⟩ := e
  refine ⟨_,hB.add hA,fun p x => ?_⟩
  rw [mul_add]
  exact (abs_sub_le _ _ _).trans (add_le_add (h p x) (e p x))

omit [DecidableEq ι] in
lemma add (h : Within s m f g) (e : Within s m k l) :
    Within s m (fun p x => f p x+k p x) (fun p x => g p x+l p x) := by
  obtain ⟨B,hB,h⟩ := h;obtain ⟨A,hA,e⟩ := e
  refine ⟨_,hB.add hA,fun p x => ?_⟩
  rw [add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans (add_le_add (h p x) (e p x))

omit [DecidableEq ι] in
lemma scale (h : Within s m f g) :
    Within s (m+1) (fun p x => s.t p*f p x) (fun p x => s.t p*g p x) := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨B,hB,fun p x => ?_⟩
  rw [←mul_sub,abs_mul,abs_of_pos (s.pos p),pow_succ',mul_assoc]
  exact mul_le_mul_of_nonneg_left (h p x) (s.pos p).le

omit [DecidableEq ι] in
lemma atMap (h : Within s m f g) (D : P → Torus.Field ι) :
    Within s m (fun p x => f p (D p x)) (fun p x => g p (D p x)) := by
  obtain ⟨B,hB,h⟩ := h
  exact ⟨B,hB,fun p x => h p _⟩

lemma poly {u v : Poly P ι} (hu : Good s a u) (hv : Good s a v) (he : Evaluation.Cong X m u v) :
    Within s m (read s u) (read s v) := hu.compare hv he

lemma vector {F G : P → Torus.Field ι}
    (h : ∀ i, Within s m (fun p x => F p x i) (fun p x => G p x i)) :
    ∃ B, Cost s B ∧ ∀ p, Near (s.t p ^ m * B p) (F p) (G p) := by
  let Q := fun i (B : P → ℝ) => ∀ p x, |F p x i - G p x i| ≤ s.t p ^ m * B p
  have he (i) (_ : i ∈ (univ:Finset ι)) : ∃ B, Cost s B ∧ Q i B := h i
  obtain ⟨B,hB,hb⟩ := Cost.common univ he (fun _ _ _ _ h' l p x =>
    (h' p x).trans (mul_le_mul_of_nonneg_left (l p) (pow_nonneg (s.pos p).le _)))
  refine ⟨_,(Cost.const s (Nat.cast_nonneg (Fintype.card ι))).mul hB,fun p x => ?_⟩
  rw [mul_left_comm (s.t p ^ m) (Fintype.card ι:ℝ)]
  apply Evaluation.vector_norm;intro i
  rw [PiLp.sub_apply,Real.norm_eq_abs]
  exact hb i (mem_univ _) p x

end Within
end HaefligerThurston.Prefix.Graded
