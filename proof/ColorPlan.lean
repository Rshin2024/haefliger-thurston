import ColorControl

/-! Choice of constants before all degree-one adjustments. -/
noncomputable section
namespace HaefligerThurston.Sheets.Triangle
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d ε : ℝ} {E U V : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))} {f g : Paint ι 1}
    {z : Cycle ι κ} {y : Bundle ι}
open Color.Source
variable {M : Type} [AddCommGroup M] {w : RawEdge ι}
variable {K C : ℕ→ℝ} {δ : ℝ} {l : List ι} {N : ℕ}

open Filter
open scoped Topology

structure Plan (ι : Type) [Fintype ι] (p t k : ℕ) (R : Gauge.Rates) where
  K : ℕ→ℝ
  B : ℕ→ℝ
  M : ℕ
  c : ℝ
  positive : 0<c
  limit : c≤1
  budget : Edge.Budget K B
  lift : ∀ {D : Gate ι p t}, D.rates=R → k<t →
    ∀ (j r : ℕ) (V : Markers ι p) (l : List ι) (y : Bundle ι),
    Terms (Eligible D k j V 1) r y → memberOf l y →
    ∀ δ : ℝ, 0<δ → δ≤c → D.bound j (k+1)=δ^18 →
    Controlled (protect V (tolerance p t) (k+3)) δ K B (tariff r M) l y

theorem choose (ι : Type) [Fintype ι] [Nonempty ι] (p t k : ℕ) (R : Gauge.Rates) :
    Nonempty (Plan ι p t k R) := by
  let A := envelope ι R p (k+1)
  have a : Edge.NN A := Localize.positive _ _ _ _
  obtain ⟨M,K,B,c,hb,hc,w⟩ := Edge.Solo.local_fill ι (small_nn a) p t
  obtain ⟨b,h,g⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp
    (eventually_ready a (tolerance_pos p t))
  refine ⟨K,B⊔triangleCost A,M,min 1 (min c b),lt_min zero_lt_one (lt_min hc h),min_le_left ..,
    ⟨hb.positive,hb.nn.sup _⟩,?_⟩
  intro D e q j r V l y u z δ hd hu v
  obtain ⟨i,h₁,h₂⟩ := (show δ≤1 ∧ δ≤c ∧ δ≤b from by simpa only [le_min_iff] using hu)
  have s : δ^18 ≤ δ := pow_le_of_le_one hd.le i (by decide)
  have m : Ready (tolerance p t) (δ^18) A := g ⟨pow_pos hd _,s.trans h₂⟩
  have a₀ : D.high (k+1) = A := by rw [Gate.high,e]
  rw [←a₀]
  rw [←v,←a₀] at m
  refine one_slot q m u z (v.trans_le s) hb ?_
  rw [a₀]
  exact w δ hd h₁ _ (D.pos _) v.le V V Set.Subset.rfl (k+2)

end HaefligerThurston.Sheets.Triangle
