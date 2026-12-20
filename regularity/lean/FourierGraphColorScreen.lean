import FourierGraphColorRules
import ChainLabels
/-!
# A single low-order allowance for all first cuts and every template
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open HaefligerThurston.Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Color
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Diagram.Grid
open scoped Diagram Classical
variable {κ κ' : Type} {E V W : Set (Ω ι)}

variable {z : Cycle ι κ} {F H : Palette ι κ (Fin (n+1))}

open Localize
variable {N b a : ℕ} {D : Localize.Gate ι N b} {U L H' K : Markers ι N}
    {q : Gauge.Tag ι} {S : Set (Space ι)} {R : Gauge.Rates}

variable {σ η : Localize.Label ι N}


def first (σ : Localize.Label ι N) := Graph.center N ∘ σ.first

omit [Fintype ι] in
lemma primary (σ : Localize.Label ι N) (i : ι) : first σ i ∈ Set.Ioc (-1:ℝ) 0 :=
  Graph.range N _

omit [Fintype ι] in
lemma covers (t : σ.Protected Set.univ) (a : k≤b) :
    Sheet.seam (first σ) (band N/2) ⊆ protect σ.walls (tolerance N b) k := by
  intro x hx
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hx
  exact ⟨(i,σ.first i),t i trivial,Localize.collar_mono (margin_ge a) hi⟩

lemma nesting (_e : σ.Edge η) (v : κ→Point n→Actual ι)
    (w : (ι→ℤ)→κ) (x : Space ι) (t : Point n) :
    Sheet.paste (first η) w v t (Sheet.change (first σ) (first η) x) -
        Sheet.change (first σ) (first η) x =
      Sheet.paste (first σ) w v t x-x :=
  Sheet.deck_change ..

open scoped RealInnerProductSpace
lemma unchanged (e : σ.Edge η) (v : Space ι) (h : v∈σ.directions) (x : Space ι) :
    ⟪v,Sheet.change (first σ) (first η) x-x⟫ = 0 := by
  apply Sheet.orthogonal
  intro i u
  exact σ.coordinate h i (by
    by_contra d
    exact u (congrArg (Graph.center N) (e.fixed i d).symm))

lemma small_band (N : ℕ) : band N/2 ≤ 1/16 := by linarith [(spaced N).small]

lemma thin (N b : ℕ) : tolerance N b ≤ band N/2 :=
  div_le_div_of_nonneg_left (spaced _).pos.le (by norm_num) (by
    linarith [Nat.cast_nonneg (α:=ℝ) b])

def Safe (D : Localize.Gate ι N b) :=
  D.scale 0 * D.high b 1 ≤ band N/2

def allowance (ι : Type) [Fintype ι] (R : Gauge.Rates) (N b : ℕ) :=
  band N/2 / (Localize.envelope ι R N b 1+1)

lemma allowance_pos (ι : Type) [Fintype ι] (R : Gauge.Rates) (N b : ℕ) :
    0<allowance ι R N b := by
  have := Localize.positive ι R N b 1
  have := (spaced N).pos
  unfold allowance;positivity

lemma safe (h : D.scale 0≤allowance ι D.rates N b) : Safe D := by
  have := Localize.positive ι D.rates N b 1
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one)
    (D.pos 0)).trans ((le_div_iff₀ (by positivity : 0<Localize.envelope ι D.rates N b 1+1)).mp h)

lemma Safe.small (e : Safe D) (j : ℕ) (v : k≤b) :
    D.bound j k*D.high k 1≤band N/2 :=
  (mul_le_mul (D.anti (Nat.zero_le _)) (envelope_mono v _) (Localize.positive _ _ _ _ _)
    (D.pos 0)).trans e

lemma Safe.pulled (e : Safe D) (j : ℕ) (v : k<b) (p : n≤N+2) :
    D.bound j k*faceCost (D.high k) n 1≤band N/2 :=
  (mul_le_mul (D.anti (Nat.zero_le _)) (((Localize.faces p).trans (envelope_mono v)) _)
    (face_nn (Localize.positive _ _ _ _) _ _) (D.pos 0)).trans e

end Color

end HaefligerThurston.Fourier.Graph
