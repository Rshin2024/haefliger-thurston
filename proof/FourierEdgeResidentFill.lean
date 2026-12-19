import FourierEdgeResidentPrism
/-!
# A supported triangle filling with every exterior color literally the identity
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

open Tower.Light
namespace Solo

lemma as_lift {x : Graph.Chains ι} (u : Resident E d A 1 x) (e : d*A 1≤1/4) :
    ∃ g : Point 1→Lifts ι, Graph.Controlled d A g ∧ g (corner 0)=1 ∧
      (∀ t, Fixed E (g t)) ∧ plot g=x := by
  obtain ⟨F,⟨g,h,q⟩,v,rfl⟩ := u
  refine ⟨g,q,base h q e,?_,(as_plot h).trans (item_sample F)⟩
  intro t y hy
  have p := Graph.Sheet.close ((q.slice t 1).trans e)
  change action (g t) y=action (1:Lifts ι) y
  apply Graph.Sheet.lift_eq p (small_one _)
  rw [h,map_one]
  exact v.norm _ hy _

theorem fill_near (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) (he : 0<ε) :
    ∃ (M : ℕ) (K B : ℕ→ℝ), Budget K B ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ E V : Set (Graph.Ω ι), Margin ε E V →
      ∀ z : Graph.Chains ι, Resident E (δ^18) A 1 z →
        ControlledFill V δ K B M z := by
  obtain ⟨M,K,B,hb,f⟩ := Solo.supported ι ha he
  refine ⟨M,K,B,hb,?_⟩
  filter_upwards [f,small_power.eventually (paid (A 1) (by norm_num : (0:ℝ)<1/4))]
    with δ a b
  intro E V u z y
  obtain ⟨g,h,e,q,rfl⟩ := as_lift y b
  exact a E V u g h e q

theorem fill (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) (he : 0<ε) :
    ∃ (M : ℕ) (K B : ℕ→ℝ) (c : ℝ), Budget K B ∧ 0<c ∧
      ∀ δ : ℝ, 0<δ → δ≤c → ∀ d : ℝ, 0≤d → d≤δ^18 →
      ∀ E V : Set (Graph.Ω ι), Margin ε E V →
      ∀ z : Graph.Chains ι, Resident E d A 1 z →
        ControlledFill V δ K B M z := by
  obtain ⟨M,K,B,hb,f⟩ := fill_near ι ha he
  obtain ⟨c,hc,v⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp f
  exact ⟨M,K,B,c,hb,hc,fun _ e w _ hd hu _ _ h _ u =>
    v ⟨e,w⟩ _ _ h _ (widen u hd hu le_rfl ha Set.Subset.rfl)⟩

open Localize
theorem local_fill (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) (N b : ℕ) :
    ∃ (M : ℕ) (K B : ℕ→ℝ) (c : ℝ), Budget K B ∧ 0<c ∧
      ∀ δ : ℝ, 0<δ → δ≤c → ∀ d : ℝ, 0≤d → d≤δ^18 →
      ∀ L W : Markers ι N, W⊆L → ∀ k : ℕ, ∀ z : Graph.Chains ι,
      Resident (protect L (tolerance N b) k) d A 1 z →
      ControlledFill (protect W (tolerance N b) (k+1)) δ K B M z := by
  obtain ⟨M,K,B,c,hb,hc,f⟩ := fill ι ha (tolerance_pos N b)
  exact ⟨M,K,B,c,hb,hc,fun δ a e d l u _ _ s k => f δ a e d l u _ _ (allowed s k _)⟩

end Solo

end HaefligerThurston.Fourier.Edge
