import AffinePlotRegion
import AffinePlotReduction

/-!
# Reduction to controlled bar inputs in one fixed small box

The support can be required to lie in any prescribed open neighborhood
of the origin, independent of the cycle, the derivative order and time.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Rapid Set Filter Real Metric CategoryTheory.Limits

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {p b r : ℕ} {A W T : ℝ} {V : Set E}

omit [FiniteDimensional ℝ E] in
lemma in_small_region {σ : Plot E p} (h : InRegion (V ∩ ball 0 1) σ) :
    Bounded 1 σ ∧ InRegion V σ := by
  constructor
  · intro t
    rw [Nat.cast_one]
    apply Fixes.inside
    intro x hx
    exact h t x (fun hx' => hx (ball_subset_closedBall hx'.2))
  · exact fun t x hx => h t x (fun h => hx h.1)

lemma small_region_cycle (v : Chain E (p+1)) (hv : differential p v = 0)
    (ho : IsOpen V) (h₀ : (0:E) ∈ V) :
    ∃ w : Chain E (p+1), differential p w = 0 ∧
      (∀ σ ∈ w.support, Bounded 1 σ) ∧ w ∈ regional V (p+1) ∧
      ∃ u : Chain E (p+2), differential (p+1) u = w - v := by
  have e : (0:E) ∈ V ∩ ball (0:E) 1 := ⟨h₀,mem_ball_self zero_lt_one⟩
  obtain ⟨_,_,_,_,_,_,_,h,hc,u,hu⟩ := compress_cycle v hv (ho.inter isOpen_ball) e
  exact ⟨_,hc,fun _ hσ => (in_small_region (h _ hσ)).1,
    fun _ hσ => (in_small_region (h _ hσ)).2,u,hu⟩

theorem box_input (v : Chain E (p+1)) (hv : differential p v = 0)
    (ho : IsOpen V) (h₀ : (0:E) ∈ V)
    (hA : 0 < A) (hW : 2*((p+1:ℕ):ℝ)*A < W) (r : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ z : Bar (Diff E), LocalInitial V (p+1) r A W T z ∧
      ∃ u : Chain E (p+2), differential (p+1) u = liftBar (p+1) z - v := by
  obtain ⟨w,hw,hb,hV,u,hu⟩ := small_region_cycle v hv ho h₀
  filter_upwards [dyadic_control w hb hA hW r,depth_small hA] with T h hd
  have ht := fun σ hσ => (h.2.support σ hσ).thin (le_max_right ..) hd
  obtain ⟨hz,t,e⟩ := mesh_lift_cycle w hw _ ht
  have hh := restrict_built h.2 (Q:=InRegion V) (fun _ hσ => regional_split hV _ hσ)
  refine ⟨_,⟨hd,hz,_,h.1,?_⟩,t+u,by rw [map_add,e,hu,sub_add_sub_cancel]⟩
  apply hh.map (vertexRead (p+1)).toAddMonoidHom
  intro σ hσ
  change Built _ _ _ (vertexRead _ (atom σ))
  rw [vertexRead_atom]
  exact .atom ⟨hσ.1.input,fun _ => hσ.2 _⟩

/-- The initial test may be taken in one fixed chart. -/
def BoxFilling (V : Set E) (p : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ W : ℝ, 2*p*A < W ∧ ∃ r : ℕ,
    ∀ᶠ T : ℝ in atTop, ∀ z : Bar (Diff E), LocalInitial V p r A W T z →
      ∃ u : Chain E (p+1), differential p u = liftBar p z

theorem homology_iff_box (ho : IsOpen V) (h₀ : (0:E) ∈ V) :
    IsZero ((simplicial E).homology (ModuleCat.of ℤ ℤ) (p+1)) ↔ BoxFilling V (p+1) := by
  rw [homology_iff_fill]
  constructor
  · intro h
    refine ⟨1,zero_lt_one,2*((p+1:ℕ):ℝ)*1+1,by linarith,1,?_⟩
    exact Eventually.of_forall (fun _ _ hz => h _ hz.initial.lift_cycle)
  · rintro ⟨A,hA,W,hW,r,h⟩ v hv
    obtain ⟨_,⟨z,hz,u,hu⟩,hf⟩ := ((box_input v hv ho h₀ hA hW r).and h).exists
    obtain ⟨w,hw⟩ := hf z hz
    exact ⟨w-u,by rw [map_sub,hw,hu,sub_sub_cancel]⟩

theorem homology_iff_small_ball (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (p : ℕ) :
    IsZero ((simplicial E).homology (ModuleCat.of ℤ ℤ) (p+1)) ↔
      BoxFilling (ball (0:E) (1/8)) (p+1) :=
  homology_iff_box isOpen_ball (mem_ball_self (by norm_num))

end HaefligerThurston.AffinePlot.Stairs
