import Peak.CSeparateInterface
import Peak.LInterface
import Peak.CGroup
import Peak.CEntry

/-! The inverse images of distinct representatives are separated at the selected band. -/
namespace Peak.Masks
open Filter

variable {d : Shape} {ι : Type} [Fintype ι] {A : ι → Maps d}
    {N : ℕ → ℕ} {G : ∀ m, Grid d (N m)} {μ : ℝ}

private theorem rep_of_close (P : Masks A N G μ) (hN : Tendsto N atTop atTop)
    (hA : ∀ a, uniformD (A a)) (a : ι) :
    ∀ᶠ m in atTop, ∀ (l : P.L) (b : ι) (k : ℕ) (x y : E d),
      A a m x = A b m y → band (N m) k * dist x y < 1 →
        P.w l m k y ≠ 0 → P.rep l a = P.rep l b := by
  obtain ⟨C, hC, hc⟩ := hA a
  have hn : Tendsto (fun m => (N m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  filter_upwards [hn.eventually (eventually_ge_atTop C)] with m hm
  intro l b k x y hxy hd hw
  by_contra hrep
  have hf := P.far l a b m k y hw hrep
  rw [← hxy, dist_comm] at hf
  have hband : 0 ≤ band (N m) k := by unfold band wh; positivity
  apply (not_lt_of_ge hf)
  calc
    _ ≤ band (N m) k * ((C + 1) * dist x y) :=
      mul_le_mul_of_nonneg_left ((hc m).dist_le x y) hband
    _ = (C + 1) * (band (N m) k * dist x y) := mul_left_comm _ _ _
    _ < (C + 1) * 1 := mul_lt_mul_of_pos_left hd (by linarith)
    _ ≤ 4 * ((N m : ℝ) + 1) := by linarith

theorem separated_cross (P : Masks A N G μ) (hN : Tendsto N atTop atTop)
    (hA : ∀ a, uniformD (A a)) (l k : P.L) (a b : ι)
    (ha : P.rep l a = a) (hb : P.rep k b = b) (hne : a ≠ b) :
    Separated N (A a)⁻¹ (A b)⁻¹ (P.w l) (P.w k) := by
  unfold Separated
  filter_upwards [P.agree, P.rep_of_close hN hA a] with m hagree hrep
  intro x j hclose
  by_cases hl : P.w l m j.val ((A a)⁻¹ m x) = 0
  · exact Or.inl hl
  right
  by_contra hk
  have e := hagree l k j.val _ _ hclose.le hl hk
  have equal : A a m ((A a)⁻¹ m x) = A b m ((A b)⁻¹ m x) :=
    ((A a m).apply_symm_apply x).trans ((A b m).apply_symm_apply x).symm
  apply hne
  calc
    a = P.rep l a := ha.symm
    _ = P.rep k a := congrFun e a
    _ = P.rep k b := hrep k b j.val _ _ equal hclose hk
    _ = b := hb

theorem separated_miss (P : Masks A N G μ) (hN : Tendsto N atTop atTop)
    (hA : ∀ a, uniformD (A a)) (e : ι) (he : A e = 1) (l : P.L)
    (a : ι) (ha : P.rep l a ≠ P.rep l e) :
    Separated N 1 (A a)⁻¹ (fun _ => 1) (P.w l) := by
  unfold Separated
  filter_upwards [P.rep_of_close hN hA e] with m hrep
  intro x j hclose
  right
  by_contra hw
  have equal : A e m x = A a m ((A a)⁻¹ m x) := by
    rw [he]
    exact ((A a m).apply_symm_apply x).symm
  exact ha (hrep l a j.val _ _ equal hclose hw).symm

end Peak.Masks
