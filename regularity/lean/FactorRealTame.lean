import FactorRealConjugate

/-!
# The exact suffix inequalities required by the commutator word

The constants are selected before the input. The inverse-map cost is
included, and conjugation uses the directly computed affine formula.
-/

noncomputable section
namespace HaefligerThurston.Factor.Concrete
open MeasureTheory Set Metric Coordinates Geometry Geometry.Data Word
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure] (a : Atlas (Space I))

structure SuffixEstimate where
  W : ℝ
  C : ℕ → ℝ
  hW : 1 ≤ W
  hC : ∀ r, 1 ≤ C r
  valid : ∀ r : ℕ, 2*bottom I < r →
    ∀ {δ η ε : ℝ} {g : Space I → Space I} (b : Data a δ η ε g),
      W * total μ (2*bottom I) g ≤ 1 → ∀ i : Fin a.m,
      orderNorm μ r (displacement (b.suffix i.castSucc)) ≤ C r * total μ r g

theorem suffix_estimates [Nonempty I] : Nonempty (SuffixEstimate μ a) := by
  obtain ⟨W,hW,h⟩ := suffix_order μ a
  choose! C hC hc using h
  refine ⟨⟨W,fun r => max 1 (C r),hW,fun _ => le_max_left _ _,?_⟩⟩
  intro r hr δ η ε g b he i
  simpa only [max_eq_right (hC r hr)] using hc r hr b he i

variable {μ a}

def SuffixEstimate.cost (z : SuffixEstimate μ a) (s i : ℕ) (K : ℕ → ℝ) : ℝ :=
  max (z.C (s+i) * (1+2*K i)) (conjugateCost I)

theorem SuffixEstimate.tame (z : SuffixEstimate μ a)
    {σ : Scale} {β : ℝ} {K : ℕ → ℝ} {g : Jet I → Space I → Space I}
    (hs : 2*bottom I + 1 < σ.s) (hk : ∀ i, 1 ≤ K i)
    (hb : z.W * K 0 * β ≤ 1) (hg : Residual μ σ β K g)
    (i : ℕ) (h : Jet I) (hh : q μ σ.s 0 h ≤ β)
    {η ε D : ℝ} (b : Data a σ.δ η ε (g h)) {A : Fin a.m → Disk (Space I)}
    (ha : b.Fits A) (hd : z.cost σ.s i K ≤ D) :
    Tame (N μ σ.s i) D (q μ σ.s i h) (b.patches A) := by
  have hn := zero_le_one.trans z.hW
  have hK (j : ℕ) := zero_le_one.trans (hk j)
  have hδ : σ.δ^2 ≤ 1 := pow_le_one₀ σ.hd.le σ.δ_one
  have hc := (le_max_left _ _).trans hd
  have hd' := (le_max_right _ _).trans hd
  have hd₀ := (conjugateCost_nn (I:=I)).trans hd'
  have h₁ := hg.budget hn (hK 0) hs hb h hh
  have h₂ := (mul_le_mul_of_nonneg_left (total_mono μ (Nat.le_succ _) _) hn).trans
    (h₁.trans hδ)
  have h₃ : total μ (σ.s+i) (g h) ≤ (1+2*K i) * q μ σ.s i h := by
    apply (hg.all i h hh).trans
    exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
      (mul_le_of_le_one_right (mul_nonneg (by norm_num) (hK i)) hδ)) (apply_nonneg _ _)
  apply tame_of_suffix (b.entry A) b.qDisk b.part_step (N_nn μ σ.s i) hd₀
  · intro j
    apply (z.valid (σ.s+i) (by omega) b h₂ j).trans
    apply (mul_le_mul_of_nonneg_left h₃ (zero_le_one.trans (z.hC _))).trans
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hc (apply_nonneg _ _)
  · intro j
    exact (b.conjugate_order μ ha (b.suffix_support j.castSucc) j (σ.s+i)).trans
      (mul_le_mul_of_nonneg_right hd' (order_nn ..))

end HaefligerThurston.Factor.Concrete
