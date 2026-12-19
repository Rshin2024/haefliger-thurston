import DetMatrix
import RankTransfer

/-!
# Detect characters on finite sums of mixed tensors

An equivariant map into one homogeneous tensor space may forget all
the other summands. We require only that each nonzero vector be
detected by at least one such map. In particular the multiplicity of
the trivial factors is unrestricted.
-/
noncomputable section
namespace HaefligerThurston.Rank
open HaefligerThurston.Determinant HaefligerThurston.Interpolation
open Matrix Module

variable {n d J : Type} [Fintype d] [Fintype n] [DecidableEq d]

abbrev Tensor (d : Type) (b l : ℕ) :=
  MixedTensor ℝ (d → ℝ) (Fin b) (Fin l)

def Anchored (ρ : Matrix d d ℝ → Matrix n n ℝ) : Prop :=
  ∀ v : n → ℝ, v ≠ 0 → ∃ (b l : ℕ) (_ : l < Fintype.card d)
    (e : (n → ℝ) →ₗ[ℝ] Tensor d b l), e v ≠ 0 ∧
      ∀ x w, lieAction (Fin b) (Fin l) (toLin' x) (e w) = e (ρ x *ᵥ w) + x.trace • e w

def MovingTensors (ρ : Matrix d d ℝ → Matrix n n ℝ) : Prop :=
  ∀ v : n → ℝ, v ≠ 0 → ∃ (b l : ℕ) (_ : b < Fintype.card d) (_ : l < Fintype.card d)
    (e : (n → ℝ) →ₗ[ℝ] Tensor d b l) (c : ℝ), e v ≠ 0 ∧
      (∀ x w, lieAction (Fin b) (Fin l) (toLin' x) (e w) = e (ρ x *ᵥ w)) ∧
      ∀ w, e (ρ 1 *ᵥ w) = c • e w

theorem Anchored.excludes {ρ : Matrix d d ℝ → Matrix n n ℝ} (h : Anchored ρ)
    {r : ℝ} (hr : 0 ≤ r) (v : n → ℝ) (hv : ∀ x, ρ x *ᵥ v = (r*x.trace) • v) :
    v = 0 := by
  by_contra hn
  obtain ⟨b,l,hl,e,he,hw⟩ := h v hn
  apply he
  apply no_positive_det_lie (by simpa [finrank_pi] using hl)
    (show 0 < r+1 from add_pos_of_nonneg_of_pos hr one_pos)
  intro T
  obtain ⟨x,rfl⟩ := Matrix.toLin'.surjective T
  rw [hw,hv,map_smul,trace_toLin'_eq,←add_smul,add_mul,one_mul]

theorem MovingTensors.excludes {ρ : Matrix d d ℝ →ₗ[ℝ] Matrix n n ℝ}
    (h : MovingTensors ρ) (v : n → ℝ) (hsl : ∀ x, x.trace = 0 → ρ x *ᵥ v = 0) :
    ∀ x, ρ x *ᵥ v = 0 := by
  intro x
  by_contra hn
  obtain ⟨b,l,hb,hl,e,c,he,hw,center⟩ := h _ hn
  have hn' : (Fintype.card d : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.zero_le _ |>.trans_lt hb).ne'
  have ht (y : Matrix d d ℝ) : e (ρ y *ᵥ v) = (c/Fintype.card d*y.trace) • e v := by
    have h0 : (y - (y.trace / (Fintype.card d : ℝ)) • 1).trace = 0 := by
      rw [trace_sub, trace_smul, trace_one, smul_eq_mul, div_mul_cancel₀ _ hn', sub_self]
    have he0 := hsl _ h0
    rw [map_sub, map_smul, sub_mulVec, smul_mulVec, sub_eq_zero] at he0
    have hy := congrArg e he0
    rw [map_smul, center, smul_smul, div_mul_eq_mul_div, mul_comm y.trace c, ← div_mul_eq_mul_div] at hy
    exact hy
  apply he
  rw [ht]
  by_cases hc : c / (Fintype.card d : ℝ) = 0
  · rw [hc,zero_mul,zero_smul]
  have h0 : e v = 0 := by
    apply no_nonzero_det_lie (by simpa [finrank_pi] using hb)
      (by simpa [finrank_pi] using hl) hc
    intro T
    obtain ⟨y,rfl⟩ := Matrix.toLin'.surjective T
    rw [hw,ht,trace_toLin'_eq]
  rw [h0,smul_zero]

variable [Fintype J] [DecidableEq J] [DecidableEq n]
theorem tensor_interpolation (g : Slots J d n) (r : ℝ) (hr : 0 ≤ r)
    (hc : ∀ i j : Option J, i ≠ j → ∀ x y, Commute (g i x) (g j y))
    (hb : ∀ i x y, g i (x*y-y*x) = g i x * g i y - g i y * g i x)
    (ht : ∀ i x, g i xᵀ = (g i x)ᵀ)
    (fixed : ∀ s : Finset J, Anchored (fun x => g none x + block (family g) s x))
    (moving : ∀ s : Finset J, MovingTensors (block (family g) s)) :
    CanSeparate (family g) (fun x => r*x.trace) := by
  refine currents_of_vectors g r hc hb ht (fun s => (fixed s).excludes hr) ?_
  intro s
  let f : Matrix d d ℝ →ₗ[ℝ] Matrix n n ℝ := (LinearMap.proj s).comp (actions g)
  exact MovingTensors.excludes (ρ:=f) (moving s)
end HaefligerThurston.Rank
