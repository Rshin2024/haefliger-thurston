import FiniteCritical.PackPartial

/-!
# Genuine infinite products of controlled columns

For b_j with displacements at most ε·2⁻ʲ, the reverse products
b_{j+m-1}⁻¹ ⋯ b_j⁻¹ converge in C^r with the explicit estimate below.
Their limits are permutations, and inverting these permutations gives
the forward tails v_j = b_j v_{j+1}. No completeness of diffeomorphism
groups, or continuity assumption on an algebraic quotient, is needed.
-/

noncomputable section
namespace Critical.Pack
open Equiv Metric Set
open FiniteOrderTools

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {r : ℕ} {ε R : ℝ} {b : ℕ → Perm E}

namespace Column

theorem term_summable (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * decay j) (b j)) (j : ℕ) (x : E) :
    Summable (fun m => term b j m x) :=
  Summable.of_norm_bounded (summable_geometric_two.mul_left (2 * letter r ε j))
    (fun m => (term_size he hs hb j m x).value)

theorem limit_regular (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * decay j) (b j)) (j : ℕ) :
    ContDiff ℝ r (series (term b j)) :=
  series_contDiff (q:=1/2) (C:=2 * letter r ε j) (by norm_num) (by norm_num)
    (term_regular he hs hb j) (fun m => size_iff.mpr (term_size he hs hb j m))

theorem limit_size (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * decay j) (b j)) (j : ℕ) :
    Rapid.Size (series (term b j)) r (4 * letter r ε j) := by
  intro x k hk
  rw [series_jet (q:=1/2) (C:=2 * letter r ε j) (by norm_num) (by norm_num)
    (term_regular he hs hb j) (fun m => size_iff.mpr (term_size he hs hb j m)) hk]
  have hsum : HasSum (fun m => 2 * letter r ε j * decay m) (4 * letter r ε j) := by
    rw [show 4 * letter r ε j = 2 * letter r ε j * 2 by ring]
    exact hasSum_geometric_two.mul_left _
  exact tsum_of_norm_bounded hsum (fun m => term_size he hs hb j m x k hk)

omit [CompleteSpace E] [NormedSpace ℝ E] in
theorem finite_eq (b : ℕ → Perm E) (j m : ℕ) :
    disp (rev b j m) = ∑ i ∈ Finset.range m, term b j i := by
  induction m with
  | zero => rw [Finset.sum_range_zero]; exact funext fun x => sub_self x
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    funext x
    rw [Pi.add_apply,term_diff]
    simp only [disp,Pi.sub_apply,id_eq]
    abel

/-- A uniform norm bound for the remainder after m factors, for *every*
derivative of order at most r. -/
theorem remainder (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * decay j) (b j)) (j m : ℕ) :
    Rapid.Size (series (term b j) - disp (rev b j m)) r (4 * letter r ε j * decay m) := by
  let t (i : ℕ) := term b j (i+m)
  have heq : series (term b j) - disp (rev b j m) = series t := by
    rw [finite_eq]
    funext x
    rw [Pi.sub_apply,Finset.sum_apply,sub_eq_iff_eq_add']
    exact ((term_summable he hs hb j x).sum_add_tsum_nat_add m).symm
  have hc (i : ℕ) : ContDiff ℝ r (t i) := term_regular he hs hb j (i+m)
  have hsize (i : ℕ) : Size r (2 * letter r ε j * decay m * (1/2)^i) (t i) := by
    have h := size_iff.mpr (term_size he hs hb j (i+m))
    rw [Nat.add_comm i m,decay_add,← mul_assoc] at h
    simpa [t, decay, Nat.add_comm i m] using h
  rw [heq]
  intro x k hk
  rw [series_jet (q:=1/2) (by norm_num) (by norm_num) hc hsize hk]
  have hsum : HasSum (fun i => 2 * letter r ε j * decay m * (1/2)^i)
      (4 * letter r ε j * decay m) := by
    rw [show 4 * letter r ε j * decay m = 2 * letter r ε j * decay m * 2 by ring]
    exact hasSum_geometric_two.mul_left _
  exact tsum_of_norm_bounded hsum (fun i => hsize i k hk x)

omit [CompleteSpace E] in
theorem limit_off (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * decay j) (b j)) (j : ℕ)
    (x : E) (hx : x ∉ closedBall 0 R) :
    series (term b j) x = 0 := by
  simp [series, fun m => term_off he hs hb j m x hx]

/-- The factorization of the inverse tails holds already for the series,
before using the inverse function theorem. -/
theorem limit_step (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * decay j) (b j)) (j : ℕ) (x : E) :
    x + series (term b j) x =
      (b j)⁻¹ x + series (term b (j+1)) ((b j)⁻¹ x) := by
  rw [series, (term_summable he hs hb j x).tsum_eq_zero_add, ←add_assoc]
  have he0 : x + term b j 0 x = (b j)⁻¹ x := (perm_eq_add_disp (b j)⁻¹ x).symm
  rw [he0,series]
  exact congrArg (fun v => (b j)⁻¹ x + v) (tsum_congr (fun m => term_step b j m x))

variable [Nontrivial E]

theorem realize (hr : 1 ≤ r) (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * decay j) (b j)) (j : ℕ) :
    ∃ U : Perm E, disp U = series (term b j) ∧ Small r R (4 * letter r ε j) U := by
  have hsize := limit_size he hs hb j
  obtain ⟨U,h,hu,hv⟩ := small_perm hr (limit_regular he hs hb j) hsize (total_lt he hs j)
  refine ⟨U,h,?_,hu,hv,?_⟩
  · intro x hx
    rw [perm_eq_add_disp U x,h,limit_off he hs hb j x hx,add_zero]
  · change Rapid.Size (disp U) r _
    rwa [h]

end Column

variable [Nontrivial E]

theorem columns (hr : 1 ≤ r) (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hb : ∀ j, Small r R (ε * (1/2)^j) (b j)) :
    ∃ v : ℕ → Perm E, (∀ j, v j = b j * v (j+1)) ∧
      (∀ j, Small r R (factor r * ε * (1/2)^j) (v j)) := by
  choose U hU hS using Column.realize hr he hs hb
  have hrec (j : ℕ) : U j = U (j+1) * (b j)⁻¹ := by
    ext x
    rw [Perm.mul_apply,perm_eq_add_disp (U j),perm_eq_add_disp (U (j+1)),hU,hU]
    exact Column.limit_step he hs hb j x
  refine ⟨fun j => (U j)⁻¹,?_,?_⟩
  · intro j
    dsimp only
    rw [hrec j,mul_inv_rev,inv_inv]
  · intro j
    have h := (hS j).inv (Column.small_total he hs j)
    rw [Column.converted] at h
    exact h

end Critical.Pack
