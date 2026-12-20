import AdjustRates

/-! A single root loss at each time and arbitrary increases in the
fixed derivative constants. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ} {D D' : Gate ι p t} {R : Gauge.Rates}
    {S : Set (Space ι)} {g : Point n → AffinePlot.Sheets.Lifts ι}
    {F : Gauge.Plots ι X} {v : Fin (n+1) → X} {l : List ι}
    {y : Bundle ι}

def root (x : ℝ) := x ^ ((18:ℝ)⁻¹)

lemma power (a : 0≤d) : root d ^ 18 = d :=
  Real.rpow_inv_natCast_pow a (by norm_num)

lemma root_pos (a : 0<d) : 0<root d := Real.rpow_pos_of_pos a _

lemma root_nn (a : 0≤d) : 0≤root d := Real.rpow_nonneg a _

lemma root_mono (a : 0≤d) (u : d≤δ) : root d ≤ root δ :=
  Real.rpow_le_rpow a u (by positivity)

lemma root_one (a : 0≤d) (b : d≤1) : root d ≤ 1 :=
  Real.rpow_le_one a b (by positivity)

lemma magnify (a : 0≤d) (b : d≤1) : d ≤ root d :=
  (power a).symm.le.trans (pow_le_of_le_one (root_nn a) (root_one a b) (by decide))

lemma tends : Filter.Tendsto root (nhds 0) (nhds 0) := by
  have c : Continuous root := continuous_id.rpow_const (fun _ => Or.inr (by norm_num))
  simpa [root] using (c.tendsto 0)

structure Change (D D' : Gate ι p t) (k : ℕ) (B : ℕ→ℝ) : Prop where
  rate : D'.rates = increase D.rates B
  scale : ∀ j, D'.scale j = root (D.scale j)
  old : D.high k ≤ B

namespace Change
variable (a : Change D D' k B)
include a

lemma prices (r : ℕ) : B ≤ D'.high r := by
  rw [Gate.high,a.rate]
  exact dominates _ _ _ _ _

lemma enlarged (j : ℕ) : D.scale j ≤ D'.scale j := by
  rw [a.scale]
  exact magnify (D.pos _) ((D.anti (Nat.zero_le _)).trans (D.small.small 0 (Nat.zero_le _)).unit)

lemma acts {y : Gauge.Tag ι} (u : D.moves j S n y) : D'.moves j S n y := by
  rw [Gate.moves,a.rate]
  exact change_actor u (a.enlarged j) (D.pos _) B

lemma weak {V : Markers ι p} (u : k≤r)
    (g : Eligible D k j V n y) : Eligible D' r j V n y :=
  Single.weaken g (protect_mono (tolerance_pos ..).le Set.Subset.rfl u) (D.pos _)
    ((a.enlarged _).trans (D'.anti (Nat.sub_le_sub_left u j)))
      (a.old.trans (a.prices _)) (Localize.positive ι D'.rates p r)

lemma adjust {V : Markers ι p} (g : Single (protect V (tolerance p t) (k+3))
    (root (D.bound j (k+1))) B n y) : Eligible D' (k+3) j V n y := by
  apply Single.weaken g Set.Subset.rfl (root_nn (D.pos _)) _ (a.prices _) (Localize.positive ι D'.rates p (k+3))
  rw [Gate.bound,Gate.bound,a.scale]
  exact root_mono (D.pos _) (D.anti (by omega))

end Change
end HaefligerThurston.Sheets.Adjust
