import Peak.LGap
import Peak.LPartition
import Peak.FTotal

/-! # A pointwise lower bound for the mass retained after all gates -/
noncomputable section
namespace Peak.Layer
open scoped Classical
variable {d : Shape} {ι : Type} [Fintype ι] {q n : ℕ}

theorem half_average (hn : 0 < n) (u : Fin n → ℝ) (hu : ∀ k, 0 ≤ u k)
    (b : ℝ) (hb : 0 ≤ b) (S : Finset (Fin n)) (hs : 2*S.card ≤ n)
    (h : ∀ k, k ∉ S → u k = b) : b/2 ≤ avg u := by
  let T := Finset.univ \ S
  have ht : n ≤ 2*T.card := by
    dsimp only [T]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ,Fintype.card_fin]
    omega
  have ht' : (n:ℝ) ≤ 2*(T.card:ℝ) := by exact_mod_cast ht
  have ht0 : (0:ℝ) < n := by exact_mod_cast hn
  rw [avg, Fintype.card_fin, le_div_iff₀ ht0]
  calc
    _ ≤ b/2 * (2 * (T.card:ℝ)) := mul_le_mul_of_nonneg_left ht' (by positivity)
    _ = ∑ _ ∈ T, b := by rw [Finset.sum_const,nsmul_eq_mul]; ring
    _ = ∑ k ∈ T, u k := Finset.sum_congr rfl fun k hk =>
      (h k (Finset.mem_sdiff.mp hk).2).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => hu k

theorem mask_mem (G : Grid d n) (f : ι → D d) (l : Key ι q) (k : ℕ) (y : E d) :
    mask G f l k y ∈ Set.Icc 0 1 :=
  value_mem _ _ _ _

theorem mask_avg (G : Grid d n) (f : ι → D d) (hn : 0 < n)
    (hbig : 2 * (Fintype.card (ι × ι) * 3) ≤ n)
    (hl : ∀ i y, 2 * level q ≤ jac (f i) y)
    (y : E d) (ht : G.total y ≤ 1) :
    max 0 (2*G.total y - 1) / 2 ≤
      avg (fun k : Fin n => ∑ l : Key ι q, mask G f l k.val y) := by
  rw [← base_eq ht]
  apply half_average hn _ (fun k => Finset.sum_nonneg fun l _ =>
    (mask_mem G f l k.val y).1) _ (clip_mem _).1 (lost n f y)
    ((Nat.mul_le_mul_left _ (lost_card n f y)).trans hbig)
  intro k hk
  exact sum_full (G.total y) (a:=fun i => jac (f i) y) (fun i => hl i y)
    (outside hk)

end Peak.Layer
