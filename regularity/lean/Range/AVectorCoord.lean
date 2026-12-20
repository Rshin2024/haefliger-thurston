import Range.AParams
import Mathlib.Data.Fintype.EquivFin

/-! Place each private digit and the single common digit on separate axes. -/
noncomputable section
namespace HTRange.A.DigitVector
open FiniteTransport

variable {p n d B L J : ℕ}

abbrev Slot (p d : ℕ) := (Fin p × Fin d) ⊕ Unit

def axes (s : Params p n d B L J) : Slot p d ↪ Fin n :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_unit, Fintype.card_fin]
    exact s.hn))

def pack (s : Params p n d B L J) (v : Slot p d → ℝ) : E n :=
  ∑ i, EuclideanSpace.single (axes s i) (v i)

lemma pack_apply (s : Params p n d B L J) (v : Slot p d → ℝ) (i : Slot p d) :
    pack s v (axes s i) = v i := by
  simp only [pack, WithLp.ofLp_sum, Finset.sum_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji.symm]
  · simp

lemma pack_bound (s : Params p n d B L J) {v : Slot p d → ℝ} {u w : ℝ}
    (hp : ∀ i j, |v (.inl (i,j))| ≤ u) (hs : |v (.inr ())| ≤ w) :
    ‖pack s v‖ ≤ (p : ℝ) * d * u + w := by
  unfold pack
  apply (norm_sum_le _ _).trans
  simp only [PiLp.norm_single, Real.norm_eq_abs, Fintype.sum_sum_type, Fintype.sum_unique]
  refine add_le_add ?_ hs
  calc
    _ ≤ ∑ _ : Fin p × Fin d, u := Finset.sum_le_sum fun i _ => hp i.1 i.2
    _ = _ := by simp [Fintype.card_prod]

lemma pack_distance (s : Params p n d B L J) {v v' : Slot p d → ℝ} {u w : ℝ}
    (hp : ∀ i j, |v (.inl (i,j)) - v' (.inl (i,j))| ≤ u)
    (hs : |v (.inr ()) - v' (.inr ())| ≤ w) :
    dist (pack s v) (pack s v') ≤ (p : ℝ) * d * u + w := by
  have he : pack s v - pack s v' = pack s (v-v') := by
    unfold pack
    rw [← Finset.sum_sub_distrib]
    simp only [Pi.sub_apply, PiLp.single_sub]
  rw [dist_eq_norm, he]
  exact pack_bound s hp hs

lemma coordinate_gap (x y : E n) (i : Fin n) : |x i - y i| ≤ dist x y := by
  simpa only [Real.dist_eq] using PiLp.dist_apply_le x y i

end HTRange.A.DigitVector
