import AffinePlotSupport

/-!
# Support-preserving reduction to the initial normalized bar cycles

The relative derivative bound includes all orders through max(r,1).
The class is represented by an explicit signed sum, and both its
affine representative and its comparison chain have the original
compact support. The final implication separates the additional
local filling assertion required for a vanishing theorem.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Stairs
open Rapid Real Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p b r : ℕ} {A W T : ℝ} {z : Bar (Diff E)}

structure Initial (p b r : ℕ) (A W T : ℝ) (z : Bar (Diff E)) : Prop where
  small : exp (-A*T) ≤ 1/4
  cycle : barBoundary z = 0
  count : ∃ N : ℕ, (N : ℝ) ≤ exp (W*T) ∧
    Built (bar (n:=p)) (Input b (max r 1) (exp (-A*T))) N z

theorem Initial.signed (h : Initial p b r A W T z) :
    ∃ l : List (Bool × (Fin (p+1) → Diff E)),
      (l.length : ℝ) ≤ exp (W*T) ∧
      (∀ x ∈ l, Input b (max r 1) (exp (-A*T)) x.2) ∧
      (l.map (fun t => if t.1 then bar t.2 else -bar t.2)).sum = z := by
  obtain ⟨_,he,hh⟩ := h.count
  obtain ⟨l,hl,hp,hz⟩ := hh.signed
  exact ⟨l,(Nat.cast_le.mpr hl).trans he,hp,hz⟩

variable [FiniteDimensional ℝ E]

lemma Initial.evaluated (h : Initial p b r A W T z) : vertexRead p (liftBar p z) = z := by
  obtain ⟨_,_,hh⟩ := h.count
  exact evaluated_lift hh h.small

lemma Initial.lift_cycle (h : Initial (p+1) b r A W T z) :
    differential p (liftBar (p+1) z) = 0 := by
  obtain ⟨_,_,hh⟩ := h.count
  rw [lifted_boundary hh h.small,h.cycle,map_zero]

theorem initial (v : Chain E (p+1)) (hv : differential p v = 0)
    (hb : v ∈ confined E b (p+1)) (hA : 0 < A) (hW : 2*((p+1:ℕ):ℝ)*A < W) (r : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ z : Bar (Diff E),
      Initial (p+1) b r A W T z ∧ liftBar (p+1) z ∈ confined E b (p+1) ∧
      ∃ u ∈ confined E b (p+2), differential (p+1) u = liftBar (p+1) z - v := by
  filter_upwards [dyadic_control v (b:=b) (fun _ h => hb h) hA hW r,depth_small hA] with T h hd
  have ht := fun σ hσ => (h.2.support σ hσ).thin (le_max_right ..) hd
  obtain ⟨hz,_⟩ := mesh_lift_cycle v hv _ ht
  exact ⟨_,⟨hd,hz,_,h.1,vertexRead_built h.2⟩,confined_lift_read (confined_split hb _) ht,
    confined_comparison hv hb ht⟩

/-- The remaining geometric input for arbitrary degree. -/
def LocalFilling (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (p : ℕ) : Prop :=
  ∀ b : ℕ, ∃ A : ℝ, 0 < A ∧ ∃ W : ℝ, 2*p*A < W ∧ ∃ r : ℕ,
    ∀ᶠ T : ℝ in atTop, ∀ z : Bar (Diff E), Initial p b r A W T z →
      ∃ u : Chain E (p+1), differential p u = liftBar p z

theorem fill_of_local (f : LocalFilling E (p+1))
    (v : Chain E (p+1)) (hv : differential p v = 0) :
    ∃ u : Chain E (p+2), differential (p+1) u = v := by
  obtain ⟨b,hb⟩ := chain_support v
  obtain ⟨A,hA,W,hW,r,h⟩ := f b
  obtain ⟨T,⟨z,hz,_,u,_,hu⟩,hf⟩ :=
    ((initial v hv (b:=b) (fun _ hσ => hb _ hσ) hA hW r).and h).exists
  obtain ⟨w,hw⟩ := hf z hz
  exact ⟨w-u,by rw [map_sub,hw,hu,sub_sub_cancel]⟩

end HaefligerThurston.AffinePlot.Stairs
