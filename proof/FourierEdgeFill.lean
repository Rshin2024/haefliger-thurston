import FourierEdgeSeparate
/-!
# Uniform supported filling for every marked difference of small actual edges
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

theorem fill_near (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) (he : 0<ε) :
    ∃ (M : ℕ) (K B : ℕ→ℝ), Budget K B ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ E V : Set (Graph.Ω ι), Margin ε E V →
      ∀ z : Graph.Chains ι, Graph.Marked E (δ^18) A 1 z →
        ControlledFill V δ K B M z := by
  obtain ⟨M,K,B,hb,f⟩ := supported ι (normal_nn ha) (by positivity : 0<2*(ε/3))
  refine ⟨M+1,K,B⊔normalCost (joinedCost A),⟨hb.positive,hb.nn.sup _⟩,?_⟩
  filter_upwards [positive,unit,f,small_power.eventually (separate ι ha he)]
    with δ hd hu e t
  intro E V m z x
  obtain ⟨u,qu,b,g,h⟩ := t _ _ m _ x
  have w := (e _ _ (core_margin m) u qu b g).add h (pow_nonneg hd.le 18)
    (pow_le_of_le_one hd.le hu (by decide))
  rwa [add_sub_cancel] at w

theorem fill (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) (he : 0<ε) :
    ∃ (M : ℕ) (K B : ℕ→ℝ) (c : ℝ), Budget K B ∧ 0<c ∧
      ∀ δ : ℝ, 0<δ → δ≤c → ∀ d : ℝ, 0≤d → d≤δ^18 →
      ∀ E V : Set (Graph.Ω ι), Margin ε E V →
      ∀ z : Graph.Chains ι, Graph.Marked E d A 1 z →
        ControlledFill V δ K B M z := by
  obtain ⟨M,K,B,hb,f⟩ := fill_near ι ha he
  obtain ⟨c,hc,v⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp f
  exact ⟨M,K,B,c,hb,hc,fun _ e w _ hd hu _ _ h _ u =>
    v ⟨e,w⟩ _ _ h _ (Localize.marked_weaken u Set.Subset.rfl hd hu (fun _ => le_rfl) ha)⟩

open Localize
variable {N : ℕ}

lemma move {x y : Space ι} {i : ι} {t r : ℝ} (h : project x ∈ Graph.collarAt i t r)
    (e : ‖y-x‖≤ε) : project y∈Graph.collarAt i t (r+ε) := by
  obtain ⟨s,hs,hv⟩ := h
  have v : |y i-x i|≤ε := by
    rw [←Real.norm_eq_abs]
    exact (PiLp.norm_apply_le (y-x) i).trans e
  refine ⟨s+(y i-x i),?_,?_⟩
  · change ((s+(y i-x i):ℝ):UnitAddCircle)=((y i:ℝ):UnitAddCircle)
    change ((s:ℝ):UnitAddCircle)=((x i:ℝ):UnitAddCircle) at hs
    rw [AddCircle.coe_add,hs,←AddCircle.coe_add]
    congr 1;abel
  · rw [add_sub_right_comm]
    exact (abs_add_le ..).trans (add_le_add hv v)

lemma allowed {L W : Markers ι N} (s : W⊆L) (k : ℕ) (ε : ℝ) :
    Margin ε (protect L ε k) (protect W ε (k+1)) := by
  rintro x y ⟨i,h,g⟩ e
  refine ⟨i,s h,?_⟩
  have u := move g e
  rwa [show margin N ε (k+1)+ε = margin N ε k by
    unfold margin;push_cast;ring] at u

theorem local_fill (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) (N b : ℕ) :
    ∃ (M : ℕ) (K B : ℕ→ℝ) (c : ℝ), Budget K B ∧ 0<c ∧
      ∀ δ : ℝ, 0<δ → δ≤c → ∀ d : ℝ, 0≤d → d≤δ^18 →
      ∀ L W : Markers ι N, W⊆L → ∀ k : ℕ, ∀ z : Graph.Chains ι,
      Graph.Marked (protect L (tolerance N b) k) d A 1 z →
      ControlledFill (protect W (tolerance N b) (k+1)) δ K B M z := by
  obtain ⟨M,K,B,c,hb,hc,f⟩ := fill ι ha (tolerance_pos N b)
  exact ⟨M,K,B,c,hb,hc,fun δ a e d l u _ _ s k => f δ a e d l u _ _ (allowed s k _)⟩


end HaefligerThurston.Fourier.Edge
