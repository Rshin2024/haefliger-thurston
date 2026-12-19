import PathsSteps
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# Decoding flags into actual Euclidean endomorphisms

The decoding map is linear and is multiplicative on the algebra
of step functions from any single flag. Its values away from the
span of the principal lower sets are immaterial.
-/

noncomputable section
namespace HaefligerThurston.Paths.Spectrum
open scoped Classical

variable {S : Type} [PartialOrder S] [OrderTop S]

lemma compare {vs : List S} (e : vs.Pairwise (· ≤ ·)) {U V : S}
    (a : U ∈ vs ∨ U = ⊤) (b : V ∈ vs ∨ V = ⊤) : U ≤ V ∨ V ≤ U := by
  rcases a with a|rfl
  · rcases b with b|rfl
    · induction vs with
      | nil => simp at a
      | cons x xs ih =>
        rcases List.mem_cons.mp a with rfl|u
        · rcases List.mem_cons.mp b with rfl|v
          · exact .inl le_rfl
          · exact .inl ((List.pairwise_cons.mp e).1 _ v)
        rcases List.mem_cons.mp b with rfl|v
        · exact .inr ((List.pairwise_cons.mp e).1 _ u)
        exact ih (List.pairwise_cons.mp e).2 u v
    exact .inl le_top
  exact .inr le_top

omit [OrderTop S] in
lemma chi_mul {U V : S} (e : U ≤ V) : chi U * chi V = chi U := by
  ext x
  by_cases h : x ≤ U
  · simp [chi,h,h.trans e]
  simp [chi,h]

abbrev Space (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := Submodule ℝ E
abbrev End (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def decode : (Space E → ℝ) →ₗ[ℝ] End E :=
  (interpolate fun V : Space E => V.starProjection).choose

lemma decode_chi (V : Space E) : decode (chi V) = V.starProjection :=
  (interpolate fun V : Space E => V.starProjection).choose_spec V

lemma decode_one : decode (1 : Space E → ℝ) = 1 := by
  rw [← chi_top,decode_chi,Submodule.starProjection_top']

lemma proj_lower {U V : Space E} (h : U ≤ V) :
    V.starProjection * U.starProjection = U.starProjection := by
  apply ContinuousLinearMap.ext
  intro x
  rw [mul_apply_eq_comp]
  exact Submodule.starProjection_eq_self_iff.mpr (h (U.starProjection_apply_mem _))

lemma decode_basis {U V : Space E} (h : U ≤ V ∨ V ≤ U) :
    decode (chi U * chi V) = decode (chi U) * decode (chi V) := by
  rw [decode_chi,decode_chi]
  rcases h with h|h
  · rw [chi_mul h,decode_chi];exact (Submodule.starProjection_comp_starProjection_of_le h).symm
  · rw [mul_comm (chi U),chi_mul h,decode_chi,proj_lower h]

variable {vs : List (Space E)} {f g : Space E → ℝ}

lemma decode_mul (a : vs.Pairwise (· ≤ ·)) (b : Step vs f) (c : Step vs g) :
    decode (f*g) = decode f * decode g := by
  apply b.induction a
  · intro U hU u
    apply c.induction a
    · intro V hV v
      rw [smul_mul_assoc,mul_smul_comm,map_smul,map_smul,decode_basis (compare a hU hV),
        map_smul,map_smul,smul_mul_assoc,mul_smul_comm]
    · intro x y hx hy
      rw [mul_add,map_add,hx,hy,map_add,mul_add]
  · intro x y hx hy
    rw [add_mul,map_add,hx,hy,map_add,add_mul]

lemma decode_bound (a : vs.Pairwise (· ≤ ·)) (b : Step vs f)
    {B : ℝ} (r : ∀ U, |f U| ≤ B) : ‖decode f‖ ≤ (2*(vs.length:ℝ)+1)*B := by
  induction vs generalizing f with
  | nil =>
    have e := r ⊤
    rw [b.empty,map_smul,decode_chi,norm_smul,Real.norm_eq_abs,List.length_nil,
      Nat.cast_zero,mul_zero,zero_add,one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (Submodule.starProjection_norm_le _)).trans e
  | cons V vs ih =>
    have e : ∀ U, |lower V vs f U| ≤ B := by
      intro U;unfold lower;split <;> exact r _
    have w := ih (List.pairwise_cons.mp a).2 (b.reduced a) e
    rw [b.split a,map_add,map_smul,decode_chi,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs]
    have p := (mul_le_of_le_one_right (abs_nonneg (f V-f (first vs))) V.starProjection_norm_le).trans
      ((abs_sub _ _).trans (add_le_add (r V) (r (first vs))))
    linarith

lemma scalar_left (a : vs.Pairwise (· ≤ ·)) (e : Step vs f) {V : Space E} (b : V ∈ vs)
    {c : ℝ} (h : ∀ U, U ≤ V → f U = c) :
    decode f * V.starProjection = c • V.starProjection := by
  have w : f*chi V = c • chi V := by
    ext U
    by_cases u : U ≤ V
    · simp [chi,u,h U u]
    simp [chi,u]
  rw [← decode_chi,← decode_mul a e (.indicator b),w,map_smul]

lemma scalar_right (a : vs.Pairwise (· ≤ ·)) (e : Step vs f) {V : Space E} (b : V ∈ vs)
    {c : ℝ} (h : ∀ U, U ≤ V → f U = c) :
    V.starProjection * decode f = c • V.starProjection := by
  rw [← decode_chi,← decode_mul a (.indicator b) e,mul_comm,decode_mul a e (.indicator b),
    decode_chi,scalar_left a e b h]

lemma supported (a : vs.Pairwise (· ≤ ·)) (e : Step vs f) {V : Space E} (b : V ∈ vs)
    (h : ∀ U, ¬U ≤ V → f U = 1) (x : E) : decode f x - x ∈ V := by
  have w : chi V * (f - 1) = f - 1 := by
    ext U
    by_cases u : U ≤ V
    · simp [chi,u]
    simp [chi,u,h _ u]
  have y := congrArg decode w
  rw [decode_mul a (.indicator b) (e.sub (.one _)),map_sub,decode_one,decode_chi] at y
  have q := DFunLike.congr_fun y x
  rw [mul_apply_eq_comp,sub_apply,one_apply_eq_self] at q
  exact Submodule.starProjection_eq_self_iff.mp q

end HaefligerThurston.Paths.Spectrum
