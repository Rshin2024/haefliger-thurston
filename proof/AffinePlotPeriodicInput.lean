import AffinePlotPeriodicBar

/-!
# The initial controlled cycles on the torus and on its universal cover

Every smooth plot cycle has such an initial representative. Filling
the lifted representatives after recovery on the distinguished sheet
is equivalent to vanishing in the original Euclidean plot homology.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot.Sheets
open Rapid Smooth Stairs Real Filter CategoryTheory.Limits

variable {ι H : Type} [Fintype ι] [Group H] {p r : ℕ} {A W T : ℝ} {φ : Pieces ι →* H}

theorem PlacedCycle.signed {z : Bar H} (h : PlacedCycle φ p r A W T z) :
    ∃ l : List (Bool × (Fin (p+1) → H)),
      (l.length : ℝ) ≤ exp (W*T) ∧
      (∀ x ∈ l, Placed φ r (exp (-A*T)) x.2) ∧
      (l.map (fun t => if t.1 then bar t.2 else -bar t.2)).sum = z := by
  obtain ⟨_,he,hh⟩ := h.count
  obtain ⟨l,hl,hp,hz⟩ := hh.signed
  exact ⟨l,(Nat.cast_le.mpr hl).trans he,hp,hz⟩

theorem placed_input (hf : Function.Injective φ) (v : Chain (Space ι) (p+1))
    (hv : differential p v = 0) (hA : 0 < A) (hW : 2*((p+1:ℕ):ℝ)*A < W) (r : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ z : Bar H, PlacedCycle φ (p+1) r A W T z ∧
      ∃ u : Chain (Space ι) (p+2),
        differential (p+1) u = liftBar (p+1) (send (undo φ) z) - v := by
  have ho : IsOpen (supportBall ι) := Metric.isOpen_ball
  have hz : (0:Space ι) ∈ supportBall ι := Metric.mem_ball_self (by norm_num)
  filter_upwards [box_input v hv ho hz hA hW r] with T h
  obtain ⟨w,hw,u,hu⟩ := h
  obtain ⟨_,_,he⟩ := hw.count
  exact ⟨_,placed φ hw,u,by rw [round_trip hf he,hu]⟩

theorem lifted_input (v : Chain (Space ι) (p+1))
    (hv : differential p v = 0) (hA : 0 < A) (hW : 2*((p+1:ℕ):ℝ)*A < W) (r : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ z : Bar (Lifts ι), PlacedCycle extend (p+1) r A W T z ∧
      ∃ u : Chain (Space ι) (p+2),
        differential (p+1) u = liftBar (p+1) (send (undo extend) z) - v :=
  placed_input (extend_injective ι) v hv hA hW r

/-- The ambient permutation group here records the actual torus action.
Every vertex used arises from an oriented smooth diffeomorphism lift. -/
theorem torus_input (v : Chain (Space ι) (p+1))
    (hv : differential p v = 0) (hA : 0 < A) (hW : 2*((p+1:ℕ):ℝ)*A < W) (r : ℕ) :
    ∀ᶠ T : ℝ in atTop, ∃ z : Bar (Equiv.Perm (UnitAddTorus ι)),
      PlacedCycle extendTorus (p+1) r A W T z ∧
      ∃ u : Chain (Space ι) (p+2),
        differential (p+1) u = liftBar (p+1) (send (undo extendTorus) z) - v :=
  placed_input (extendTorus_injective ι) v hv hA hW r

def PlacedFilling (φ : Pieces ι →* H) (p : ℕ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ W : ℝ, 2*p*A < W ∧ ∃ r : ℕ,
    ∀ᶠ T : ℝ in atTop, ∀ z : Bar H, PlacedCycle φ p r A W T z →
      ∃ u : Chain (Space ι) (p+1), differential p u = liftBar p (send (undo φ) z)

theorem homology_iff_placed (hf : Function.Injective φ) :
    IsZero ((simplicial (Space ι)).homology (ModuleCat.of ℤ ℤ) (p+1)) ↔ PlacedFilling φ (p+1) := by
  rw [homology_iff_fill]
  constructor
  · intro h
    refine ⟨1,zero_lt_one,2*((p+1:ℕ):ℝ)*1+1,by linarith,1,?_⟩
    exact Eventually.of_forall (fun _ _ hz => h _ (restored hf hz).initial.lift_cycle)
  · rintro ⟨A,hA,W,hW,r,h⟩ v hv
    obtain ⟨_,⟨z,hz,u,hu⟩,hf'⟩ := ((placed_input hf v hv hA hW r).and h).exists
    obtain ⟨w,hw⟩ := hf' z hz
    exact ⟨w-u,by rw [map_sub,hw,hu,sub_sub_cancel]⟩

theorem homology_iff_lifted (ι : Type) [Fintype ι] (p : ℕ) :
    IsZero ((simplicial (Space ι)).homology (ModuleCat.of ℤ ℤ) (p+1)) ↔
      PlacedFilling (extend (ι:=ι)) (p+1) := homology_iff_placed (extend_injective ι)

end HaefligerThurston.AffinePlot.Sheets
