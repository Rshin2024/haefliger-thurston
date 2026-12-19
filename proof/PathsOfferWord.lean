import PathsOfferRates

/-! Smooth lifted realizations for the entire finite actor word. -/

noncomputable section
namespace HaefligerThurston.Paths.Offer
open Fourier Fourier.Graph Fourier.Tower Smooth Localize
open AffinePlot AffinePlot.Sheets
open scoped Classical Diagram ContDiff RealInnerProductSpace

variable {ι I : Type} [Fintype ι] {p t m n c j : ℕ} {D : Localize.Gate ι p t}
    {B : Manual ι I p} {i l : I} {F : Model ι (Fin (m+1))} {S : Submodule ℝ (Space ι)}
    {z : Gauge.Tag ι}

variable [Nonempty ι]

omit [Nonempty ι] in
lemma constant_valid (m : ℕ) (g : Lifts ι) :
    FiniteSlot.Valid (fun _ : Point m => g.val) := by
  have b (v : Lifts ι) : FiniteSlot.Bounded (Gauge.offset m v) :=
    FiniteSlot.Bounded.of_size (Gauge.offset_smooth m v)
      (fun _ => ⟨_,Gauge.offset_size m (le_refl _)⟩)
  exact ⟨fun _ => g.val,⟨b g,b g⁻¹⟩,fun _ => rfl⟩

lemma valid {g : Point m → Lifts ι} (a : m≤p+2)
    (h : Gauge.Realizes (actual F) id S D.rates (D.scale j) g) :
    FiniteSlot.Valid (fun q => (g q).val) := by
  let x := fun q => (g q*(g (corner 0))⁻¹).val
  have b : Fourier.Slot.small (D.scale j) (Gauge.normCost ι D.rates m) x := h.normalized
  have e : D.scale j*Gauge.normCost ι D.rates m 1≤1/2 :=
    (mul_le_mul_of_nonneg_left (Localize.starts a _) (D.pos _)).trans
      ((D.prepared j 0).small 0 (Nat.zero_le _)).base
  have y := (Fourier.Slot.valid b (Gauge.norm_nn _ _ _) (D.pos _) e).1
  have w : x * (fun _ : Point m => (g (corner 0)).val) = fun q => (g q).val := by
    funext q
    change (g q*(g (corner 0))⁻¹*g (corner 0)).val = _
    rw [inv_mul_cancel_right]
  exact w ▸ y.mul (constant_valid m (g (corner 0)))

lemma leg (hm : m≤p+2) (e : B.Leg D i l F) (u : S ≤ (B.label i).symmetry) (v : j ≤ B.stage i) :
    ∃ g, Actual (S:Set _) (initial p t D.rates) (D.scale j) F g := by
  obtain ⟨g,h,w⟩ := e.uses m id
  refine ⟨g,?_,?_,valid (D:=D) hm h,?_⟩
  · intro q;exact Graph.injective _ (Graph.tracks_value h.tracks _)
  · intro q
    exact ⟨w q,h.forward q,fun v hv => (h.commutes q).1 _ (u hv)⟩
  obtain ⟨U,hU,a,y⟩ := h.variation
  exact ⟨U,hU,fun r => Gauge.resize (a r) le_rfl
    (mul_le_mul_of_nonneg_right (D.anti v) (D.rates.ja _ _)),y⟩

lemma route (hm : m≤p+2) (h : Ready p t) (e : B.Route D i l F) (u : S ≤ (B.label i).symmetry)
    (r : j=0 ∨ j+(B.height i-B.height l) ≤ B.stage i)
    (a : B.height i-B.height l ≤ c) (b : c≤p) :
    ∃ g, Actual (S:Set _) ((initial p t D.rates).atDepth c) (D.scale j) F g := by
  induction e generalizing c with
  | unit => exact ⟨_,Actual.unit _ _ _ (D.pos _)⟩
  | @next i k l F G x y ih =>
    have d := x.drop
    have f := y.le
    have g := x.near.1
    cases c with
    | zero => omega
    | succ c =>
      obtain ⟨w,s⟩ := leg hm x u (show j ≤ B.stage i by omega)
      obtain ⟨z,v⟩ := ih (u.trans (nested x.edge)) (by omega)
        (show B.height k-B.height l ≤ c by omega) (by omega)
      have w' : Actual (S:Set _) ((initial p t D.rates).atDepth c) (D.scale j) F w :=
        s.weaken ((initial p t D.rates).mono (Nat.zero_le c)) (D.pos _)
      exact ⟨_,w'.mul v (depth h _ (by omega)) (D.pos _) (gate_one _ _)⟩

lemma word (hm : m≤p+2) (h : Ready p t) (e : B.Word D i l m z) :
    ∃ (F : Model ι (Fin (m+1))) (g : Point m → Lifts ι),
      B.Route D i l F ∧ z=Color.draw F ∧
      Actual ((B.label i).directions:Set _) (rates p t D.rates)
        (D.scale (B.stage i-p)) F g := by
  obtain ⟨F,r,u⟩ := e
  obtain ⟨g,x⟩ := route (j:=B.stage i-p) hm h r (B.label i).available
    (by have := r.charge;omega) r.charge le_rfl
  exact ⟨F,g,r,u,x⟩

end HaefligerThurston.Paths.Offer
