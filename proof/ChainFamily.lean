import ChainOrdinary

/-! Simultaneous versions. The integer levels of a whole tail are
prescribed and the resulting prices are measured on precisely those
levels. -/
noncomputable section
namespace HaefligerThurston.Localize
open Smooth Fourier Fourier.Tower Fourier.Tower.Round Wall
open Refinement Refinement.Tuples Finsupp Telescope
open scoped Diagram Classical RealInnerProductSpace
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {n m k p t a r : ℕ} {b : Bootstrap.Parameters} {Q : Plan ι b} {τ : Trace Q J} {ν : J}
    {D : Gate ι Q.d t} {V : Set (Space ι)}

open Filter AffinePlot AffinePlot.Sheets
variable {x : ℕ → Normal (Actual ι)} {l : ℕ → ℕ}
    {v : Pass.Solution (Prefix.Phase.standard ι)}

def quantitative (τ : Trace Q J) (L : Levels τ.family) (m : ℕ) :=
  Priced L (fun i => rowCost Q.d (totalPrice τ i) (Fintype.card ι)) ∧
  Priced L (fun i => width Q.d m (totalPrice τ i) (Fintype.card ι))

theorem expenses (τ : Trace Q J) (L : Levels τ.family) (m : ℕ) :
    quantitative τ L m :=
  ⟨(Priced.total L).rows _ _,(Priced.total L).widths (M:=fun _ => m) (Priced.const L m) _ _⟩

def Valid (u : Seed.Result v l x m) (t : ℕ) (R : Gauge.Rates) (d : ℝ) (j : ℕ) :=
  ∃ h : Light.Prepared (u.input.entry j).trace R v.plan.d t,
    Nonempty (checks u.input.trace j h.gate (x j) m) ∧
    (∀ i, Gauge.shrink u.input.trace (j,i) ≤ d) ∧ u.levels.ρ (Tower.start j) = l j

theorem family (u : Seed.Result v l x m) (hd : 0 < v.plan.d)
    (h : ∀ᶠ j in atTop, Light.Supported (x j) v.plan.d)
    (t : ℕ) (e : actions ι v.plan.d ≤ t) (ε : ℝ) (hε : 0 < ε) :
    ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in atTop, Valid u t R d j := by
  obtain ⟨R,a,g⟩ := Light.simultaneous u hd h t hε
  refine ⟨R,a,fun d w => ?_⟩
  filter_upwards [g d w] with j b
  obtain ⟨h,⟨y⟩,s,c,v,f⟩ := b
  exact ⟨h,⟨y.all f s e⟩,c,v⟩

theorem simultaneous (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (p : ℕ) (e : 0<p) (le : p≤Fintype.card ι) :
    ∃ v : Pass.Solution (Prefix.Phase.standard ι), v.plan.d=p ∧
      ∀ (m : ℕ) (l : ℕ → ℕ), Tendsto l atTop atTop →
      ∀ f : ℕ → Set (Lifts ι), Seed.Small l f →
      ∀ z : ℕ → Normal (Actual ι), (∀ j, Terms (Seed.simplex (f j) p) m (z j)) →
      (∀ j, (Tuples.translations _).q (Tuples.d _ (z j)) = 0) →
      (∀ᶠ j in atTop, Light.Supported (z j) p) →
      ∃ k : ℕ, ∃ u : Seed.Result v (Seed.tail l k) (Seed.tail z k) m,
        quantitative u.input.trace u.levels m ∧
        ∀ t, actions ι p ≤ t → ∀ ε : ℝ, 0<ε →
        ∃ R : Gauge.Rates, R.small ≤ ε ∧ ∀ d : ℝ, 0 < d → ∀ᶠ j in atTop, Valid u t R d j := by
  obtain ⟨v,h,g⟩ := Seed.arrays ι _ e le
  refine ⟨v,h,?_⟩
  intro m l hl f hf z a b c
  obtain ⟨k,⟨u⟩⟩ := g m l hl f hf z a b
  refine ⟨k,u,expenses _ _ _,?_⟩
  intro t ht ε hε
  apply family u (by omega) _ t (by rw [h];exact ht) ε hε
  rw [h]
  exact (tendsto_add_atTop_nat k).eventually c

end HaefligerThurston.Localize
