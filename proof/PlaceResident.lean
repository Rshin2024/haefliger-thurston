import PlaceSmooth
import ThinPlotSet

/-!
# Actual smooth placement of a fitted simultaneous simplex

The array lies in the coordinate windows of a given plan. Every
restriction is normalized on the right by the value at its last
vertex. Multiplicativity gives exact compatibility with placement.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid AffinePlot Set Metric Filter Real
open ThinArray (Weight Witness Simplex PlotOver)

variable {I S D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {B : Plan I S} {a : Weight I}
  {b : Weight S} {v : Witness b} {n m k : ℕ} {K : ℝ}

structure Resident (B : Plan I S) (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (K : ℝ) (n : ℕ) where
  family : Simplex a ℝ (D × P) n
  fit : ∀ i t, Fixes (window D P K (B.radius i)) ((family.val i).val t)

namespace Resident

@[ext] lemma ext {σ τ : Resident B a D P K n} (h : ∀ i, σ.family.val i = τ.family.val i) :
    σ = τ := by
  cases σ
  cases τ
  congr
  exact ThinArray.Simplex.ext h

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

def pull (σ : Resident B a D P K n) (u : Fin (m+1) → Point n) : Resident B a D P K m where
  family := σ.family.pull u
  fit i t := by
    change Fixes _ (((σ.family.val i).pull u).val t)
    rw [Plot.pull_apply]
    exact (σ.fit i _).mul (σ.fit i _).inv

lemma pull_id (σ : Resident B a D P K n) : σ.pull corner = σ :=
  ext (fun i => (σ.family.val i).pull_identity)

lemma pull_comp (σ : Resident B a D P K n) (u : Fin (m+1) → Point n)
    (z : Fin (k+1) → Point m) : (σ.pull u).pull z = σ.pull (fun i => bary u (z i)) :=
  ext (fun i => (σ.family.val i).pull_comp u z)

def sample (σ : Resident B a D P K n) (hB : B.Suitable a) (t : Point n) :
    B.source D P K := by
  refine ⟨fun i => (σ.family.val i).val t,?_,fun i => σ.fit i t⟩
  obtain ⟨w,h⟩ := σ.family.property
  exact hB.weaken (h.slice (fun _ => t)).decay

lemma sample_last (σ : Resident B a D P K n) (hB : B.Suitable a) :
    σ.sample hB (last n) = 1 := Subtype.ext (funext fun i => (σ.family.val i).based)

lemma sample_pull (σ : Resident B a D P K n) (hB : B.Suitable a)
    (u : Fin (m+1) → Point n) (t : Point m) :
    (σ.pull u).sample hB t = σ.sample hB (bary u t) * (σ.sample hB (u (Fin.last m)))⁻¹ :=
  Subtype.ext (funext fun i => (σ.family.val i).pull_apply u t)

def output (σ : Resident B a D P K n) (hB : B.Suitable a) (hK : 1 ≤ K) (o : S) :
    Plot (Space D P) n where
  val t := B.gather hK (σ.sample hB t) o
  smooth := by
    obtain ⟨w,h⟩ := σ.family.property
    exact Plan.packed_admits hB hK h (fun _ _ => rfl) o
  based := by rw [sample_last,map_one];rfl

lemma output_pull (σ : Resident B a D P K n) (hB : B.Suitable a) (hK : 1 ≤ K)
    (u : Fin (m+1) → Point n) (o : S) :
    (σ.pull u).output hB hK o = (σ.output hB hK o).pull u := by
  apply Plot.ext
  intro t
  rw [Plot.pull_apply]
  change B.gather hK ((σ.pull u).sample hB t) o = _
  rw [sample_pull,map_mul,map_inv]
  rfl

def placedPlot (σ : Resident B a D P K n) (hB : B.Suitable a) (hK : 1 ≤ K) (o : S) :
    Plot ((ℝ × D) × P) n where
  val t := linearChange (regroup D P) ((σ.output hB hK o).val t)
  smooth := admissible_linear (σ.output hB hK o).smooth _
  based := by rw [Plot.based,map_one]

def placed (σ : Resident B a D P K n) (hB : B.Suitable a) (hK : 1 ≤ K) (e : v.val = B.L) :
    Simplex b (ℝ × D) P n := by
  refine ⟨σ.placedPlot hB hK,v,?_,K,zero_le_one.trans hK,?_⟩
  · obtain ⟨w,h⟩ := σ.family.property
    exact Plan.varying_linear (regroup D P)
      (Plan.packed_varying hB hK e (p:=σ.sample hB) h (fun _ _ => rfl))
  · intro i t
    rw [e]
    have H := (B.collection hK (σ.sample hB t)).2
    exact ThinArray.fixes_linear (regroup D P) (B.output_room H i) (fun _ h => h)

lemma placed_pull (σ : Resident B a D P K n) (hB : B.Suitable a) (hK : 1 ≤ K)
    (e : v.val = B.L) (u : Fin (m+1) → Point n) :
    (σ.pull u).placed hB hK e = (σ.placed hB hK e).pull u := by
  apply ThinArray.Simplex.ext
  intro i
  apply Plot.ext
  intro t
  change linearChange (regroup D P) (((σ.pull u).output hB hK i).val t) =
    ((σ.placedPlot hB hK i).pull u).val t
  rw [output_pull,Plot.pull_apply,Plot.pull_apply,map_mul,map_inv]
  rfl

end Resident
end HaefligerThurston.Placement
