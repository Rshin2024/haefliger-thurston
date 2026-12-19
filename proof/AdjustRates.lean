import ColorPlan
import PathsLaunch

/-! Enlarge the joint derivative bounds without changing the price
of the constant part of any actor. -/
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

def increase (R : Gauge.Rates) (B : ℕ→ℝ) : Gauge.Rates :=
  { R with joint := fun n r => max (R.joint n r) (B r)
           ja := fun n r => (R.ja n r).trans (le_max_left ..) }

lemma norm_mono (ι : Type) [Fintype ι] (R : Gauge.Rates) (B : ℕ→ℝ) (n : ℕ) :
    Gauge.normCost ι R n ≤ Gauge.normCost ι (increase R B) n := by
  intro r
  dsimp only [Gauge.normCost,Gauge.price,increase]
  apply mul_le_mul_of_nonneg_right
  · exact mul_le_mul_of_nonneg_left (le_max_left ..) (Nat.cast_nonneg _)
  · exact pow_nonneg (add_nonneg (Gauge.reverse_nn ..) zero_le_one) _

lemma norm_new (ι : Type) [Fintype ι] (R : Gauge.Rates) (B : ℕ→ℝ) (n : ℕ) :
    B ≤ Gauge.normCost ι (increase R B) n := by
  intro r
  have a : 1 ≤ Gauge.reverseCost ι (increase R B) (r+1) + 1 :=
    le_add_of_nonneg_left (Gauge.reverse_nn ..)
  have u : (1:ℝ) ≤ r.factorial := by exact_mod_cast r.factorial_pos
  apply (show B r ≤ (increase R B).joint n r from le_max_right ..).trans
  exact (le_mul_of_one_le_left ((increase R B).ja n r) u).trans
    (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) ((increase R B).ja n r))
      (one_le_pow₀ a))

lemma dominates (ι : Type) [Fintype ι] (R : Gauge.Rates) (B : ℕ→ℝ) (p k : ℕ) :
    B ≤ envelope ι (increase R B) p k :=
  (norm_new ι R B 0).trans ((Localize.starts (Nat.zero_le _)).trans (envelope_mono (Nat.zero_le _)))

lemma actual (b : Gauge.Realizes F v S R d g) (e : d≤δ) (a : 0≤d) (B : ℕ→ℝ) :
    Gauge.Realizes F v S (increase R B) δ g := by
  apply enlarge _ e
  exact ⟨b.tracks,b.vertex,b.smooth,b.small,b.forward,b.reverse,b.commutes,
    Gauge.Varies.mono b.variation a (fun _ => le_max_left ..),
    Gauge.Extension.mono b.normalized a (norm_mono _ _ _ _)⟩

lemma change_actor {y : Gauge.Tag ι} (h : Localize.Actor ε R S d n y) (e : d≤δ) (a : 0≤d)
    (B : ℕ→ℝ) : Localize.Actor ε (increase R B) S δ n y := by
  obtain ⟨F,h,rfl⟩ := h
  refine ⟨F,?_,rfl⟩
  intro m f
  obtain ⟨w,b,t⟩ := h m f
  exact ⟨w,actual b e a B,t⟩

end HaefligerThurston.Sheets.Adjust
