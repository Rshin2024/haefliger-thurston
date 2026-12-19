import HigherRealTorusCap

/-! The polynomial packing of EvaluationPack and EvaluationBand
for closed Lie subspaces that need not be ideals. -/

noncomputable section
namespace HaefligerThurston.TorusJets.Encode
open WeightedCE WeightedCE.Grading Polynomial Evaluation
open Evaluation.Poly (toTerm embed poly flat)

variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {D : Chart ι A} {S : Submodule ℚ (ι → A)} (s : Closed D S)

def pack : Loop s →ₗ[ℚ] (ι → A[X]) := Finsupp.lsum ℚ (toTerm S)

lemma pack_pure (i : ℤ) (u : S) (j : ι) :
    pack s (Loop.pure s i u) j = C (u.val j) * X^i.toNat := by
  change (Finsupp.lsum ℚ (toTerm S) (Finsupp.single i u)) j = _
  rw [Finsupp.lsum_single];rfl

lemma pack_form (i : ℤ) (u : S) :
    pack s (Loop.pure s i u)  = ((X : A[X])^i.toNat) • ((embed D).hom ∘ u.val) := by
  funext j
  rw [pack_pure, mul_comm];rfl

def index (i : ℤ) : Loop s →ₗ[ℚ] S := Finsupp.lapply i

lemma index_pure (i j : ℤ) (u : S) :
    index s j (Loop.pure s i u) = if i=j then u else 0 :=
  Finsupp.single_apply

lemma index_ext {x y : Loop s} (h : ∀ i, index s i x = index s i y) : x = y :=
  Finsupp.ext h

section Laurent
variable {a N : ℤ} {x y : Loop s}

lemma index_low (hx : x ∈ (Loop.grading s).lower a) {j : ℤ} (hj : j < a) :
    index s j x = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k,hk,⟨u,rfl⟩⟩ := hx
    rw [index_pure,ite_eq_right (by omega)]
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add,h,k,add_zero]
  | smul _ _ _ h => rw [map_smul,h,smul_zero]

lemma index_mask (N j : ℤ) (x : Loop s) :
    index s j ((Loop.grading s).mask N x) =
      if j<N then index s j x else 0 := by
  induction x using Loop.induction s with
  | zero => simp
  | add x y h k => rw [map_add,map_add,h,k,map_add];split <;> simp
  | one i u =>
    have e : (Loop.grading s).mask N (Loop.pure s i u) =
        if i<N then Loop.pure s i u else 0 :=
      mask_pure N (⟨i,_,⟨u,rfl⟩⟩ : Slot (Loop.grading s))
    rw [e]
    by_cases h : i=j
    · subst j; split <;> simp
    · have he : index s j (Loop.pure s i u) = 0 := by rw [index_pure,ite_eq_right h]
      split_ifs <;> simp [he]

lemma pack_coeff (ha : 0 ≤ a) (hx : x ∈ (Loop.grading s).lower a)
    (j : ι) (k : ℕ) : (pack s x j).coeff k = (index s k x).val j := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,⟨u,rfl⟩⟩ := hx
    rw [pack_pure, coeff_C_mul_X_pow,index_pure]
    split_ifs with h e e
    · rfl
    · omega
    · omega
    · rfl
  | zero => simp
  | add _ _ _ _ h k => simp only [map_add,Pi.add_apply,coeff_add,h,k,Submodule.coe_add]
  | smul _ _ _ h => simp only [map_smul,Pi.smul_apply,coeff_smul,h,Submodule.coe_smul_of_tower]

lemma pack_lie (ha : 0 ≤ a) (hx : x ∈ (Loop.grading s).lower a)
    (hy : y ∈ (Loop.grading s).lower a) :
    pack s ⁅x,y⁆ = vfBracket (poly D) (pack s x) (pack s y) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i,hi,⟨u,rfl⟩⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨j,hj,⟨v,rfl⟩⟩ := hy
      rw [Loop.lie_pure, pack_form, pack_form, pack_form,
        scale_pair ((flat D).pow _) ((flat D).pow _), ←(embed D).bracket, ←pow_add,
        show (i+j).toNat=i.toNat+j.toNat by omega]
      rfl
    | zero => funext j; simp [vfBracket,act]
    | add _ _ _ _ h k => rw [lie_add,map_add,map_add,h,k,vf_lin_right]
    | smul _ _ _ h => rw [lie_smul,map_smul,map_smul,h,vf_smul_right]
  | zero => funext j; simp [vfBracket,act]
  | add _ _ _ _ h k => rw [add_lie,map_add,map_add,h,k,vf_lin_left]
  | smul _ _ _ h => rw [smul_lie,map_smul,map_smul,h,vf_smul_left]


end Laurent

section Band
variable {a N : ℕ} {x y : Loop s}

abbrev Band (a N : ℕ) := (Loop.grading s).Slice a N (Int.natCast_nonneg a)

def polynomial (a N : ℕ) : Band s a N →ₗ[ℚ] (ι → A[X]) :=
  (pack s).comp Slice.incl

lemma masked (hx : x ∈ (Loop.grading s).lower a) (N : ℕ) :
    Close (X : A[X]) N (pack s ((Loop.grading s).mask N x)) (pack s x) := by
  intro i
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_sub, pack_coeff s (Int.natCast_nonneg a) (mask_lower _ hx),
    pack_coeff s (Int.natCast_nonneg a) hx, index_mask, ite_eq_left (by omega), sub_self]

lemma polynomial_low (v : Band s a N) (i : ι) : X^a ∣ polynomial s a N v i := by
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [polynomial, LinearMap.comp_apply, pack_coeff s (Int.natCast_nonneg a) (Slice.lower_incl v),
    index_low s (Slice.lower_incl v) (by omega)]
  rfl

lemma polynomial_bracket (v w : Band s a N) : Close (X : A[X]) N (polynomial s a N ⁅v,w⁆)
    (vfBracket (poly D) (polynomial s a N v) (polynomial s a N w)) := by
  rw [polynomial,LinearMap.comp_apply,LinearMap.comp_apply,LinearMap.comp_apply, Slice.incl_lie,
    ← pack_lie s (Int.natCast_nonneg a) (Slice.lower_incl v) (Slice.lower_incl w)]
  exact masked s (lower_closes (Int.natCast_nonneg a) _ (Slice.lower_incl v) _ (Slice.lower_incl w)) N

lemma polynomial_injective {v w : Band s a N}
    (h : Close (X : A[X]) N (polynomial s a N v) (polynomial s a N w)) : v = w := by
  apply Slice.incl_injective
  apply index_ext
  intro j
  by_cases hj : j < (a:ℤ)
  · rw [index_low s (Slice.lower_incl v) hj, index_low s (Slice.lower_incl w) hj]
  by_cases hk : j < (N:ℤ)
  · have e : (j.toNat:ℤ)= j := by omega
    apply Subtype.ext;funext i
    have q := X_pow_dvd_iff.mp (h i) j.toNat (by omega)
    rw [coeff_sub,sub_eq_zero,polynomial,LinearMap.comp_apply,LinearMap.comp_apply,
      pack_coeff s (Int.natCast_nonneg a) (Slice.lower_incl v),
      pack_coeff s (Int.natCast_nonneg a) (Slice.lower_incl w), e] at q
    exact q
  rw [← Slice.fixed v, ← Slice.fixed w, index_mask, index_mask, ite_eq_right hk, ite_eq_right hk]

lemma realize (a N : ℕ) (F : ι → A[X])
    (mem : ∀ k, (fun i => (F i).coeff k) ∈ S) (low : ∀ i, X^a ∣ F i) :
    ∃ v : Band s a N, Close (X : A[X]) N (polynomial s a N v) F := by
  let u : ℕ → S := fun k => ⟨_,mem k⟩
  let x := ∑ k ∈ Finset.range N, Loop.pure s k (u k)
  have hx : x ∈ (Loop.grading s).lower a := by
    apply Submodule.sum_mem
    intro k _
    by_cases h : a ≤ k
    · exact pure_lower (Int.ofNat_le.mpr h) (show _ ∈ (Loop.grading s).G k from ⟨u k,rfl⟩)
    have hu : u k = 0 := by
      apply Subtype.ext; funext i
      exact X_pow_dvd_iff.mp (low i) k (by omega)
    rw [hu,map_zero]
    exact Submodule.zero_mem _
  let v : Band s a N := ⟨_,Submodule.mem_map.mpr ⟨x,hx,rfl⟩⟩
  refine ⟨v,fun i => (masked s hx N i).trans ?_⟩
  apply X_pow_dvd_iff.mpr
  intro k hk
  rw [coeff_sub,pack_coeff s (Int.natCast_nonneg a) hx]
  have e : index s k x = u k := by
    unfold x
    rw [map_sum]
    simp [index_pure,Finset.mem_range,hk]
  rw [e]; exact sub_self _


lemma polynomial_law (x y : Band s a N) (ts : Hopf.Terms) :
    Close (X : A[X]) N (polynomial s a N (Hopf.law ts x y))
      (merge (poly D) 1 ts (polynomial s a N x) (polynomial s a N y)) :=
  map_law _ (flat D) (polynomial_bracket s) x y ts

lemma positive (ha : 1 ≤ a) (v : Band s a N) (i : ι) : X ∣ polynomial s a N v i :=
  dvd_trans (by simpa using pow_dvd_pow (X : A[X]) ha) (polynomial_low s v i)

theorem band_assoc (ha : 1 ≤ a) {ts : Hopf.Terms} (h : BCH N ts) :
    Hopf.AssociativeOn ts (Band s a N) :=
  Evaluation.associative (polynomial s a N) (flat D) isRegular_X.left (polynomial_bracket s)
    (positive s ha) (fun _ _ => polynomial_injective s) h

end Band
end HaefligerThurston.TorusJets.Encode
