import FourierEdgeEnvelope
/-!
# Simultaneous estimates before cancellation of signed triangle lists
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

variable {K : ℕ→ℝ}

theorem signed {X Y : Type} [AddCommGroup X] [AddCommGroup Y] {P : X→Prop}
    {x : X} (h : Budget K B) (f : Y→+X) (Q : (ℕ→ℝ)→Y→Prop)
    (w : ∀ ⦃C D⦄, C≤D → NN D → ∀ y, Q C y → Q D y)
    (e : ∀ x, P x → ∃ C, NN C ∧ Through K C B δ ∧
       ∃ y, Terms (Q C) m y ∧ f y=x) (u : Terms P n x) :
    ∃ C, NN C ∧ Through K C B δ ∧ ∃ y, Terms (Q C) (n*m) y ∧ f y=x := by
  induction u with
  | zero => exact ⟨B,h.nn,Through.refl K B δ,0,.empty,map_zero _⟩
  | single h => rw [one_mul];exact e _ h
  | neg _ ih =>
    obtain ⟨C,a,b,y,p,rfl⟩ := ih
    exact ⟨C,a,b,_,p.neg,map_neg _ _⟩
  | add _ _ ih ik =>
    obtain ⟨C,a,b,y,p,rfl⟩ := ih
    obtain ⟨D,_,c,z,q,rfl⟩ := ik
    have j : NN (C⊔D) := a.sup _
    rw [add_mul]
    exact ⟨_,j,b.sup c,_,(p.relax (w le_sup_left j)).add (q.relax (w le_sup_right j)),
      map_add _ _ _⟩
  | enlarge _ e ih =>
    obtain ⟨C,a,b,y,p,rfl⟩ := ih
    exact ⟨C,a,b,_,p.enlarge (Nat.mul_le_mul_right _ e),rfl⟩

variable {I : Type} {z : Graph.Chains ι} {P : Graph.Chains ι→Prop}

lemma list (h : Budget K B) (hd : 0≤δ)
    (e : ∀ z, P z → ControlledFill V δ K B m z) (u : Terms P n z) :
    ControlledFill V δ K B (n*m) z :=
  signed h (Diagram.face _) (fun C => Graph.Marked V δ C 2)
    (fun _ _ a b _ w => Localize.marked_weaken w Set.Subset.rfl hd le_rfl a b) e u

lemma Solo.list (h : Budget K B) (hd : 0≤δ)
    (e : ∀ z, P z → Solo.ControlledFill V δ K B m z) (u : Terms P n z) :
    Solo.ControlledFill V δ K B (n*m) z :=
  signed h (Diagram.face _) (fun C => Tower.Light.Resident V δ C 2)
    (fun _ _ a b _ w => Solo.widen w hd le_rfl a b Set.Subset.rfl) e u

variable {Z : I→Graph.Chains ι} {s : I→ℝ} {M : I→ℕ} {W : I→Set (Graph.Ω ι)}

theorem family (h : Budget K B) (hs : Tendsto s cofinite (𝓝 0)) (hd : ∀ i, 0≤s i)
    (u : ∀ i, s i≤δ) (e : ∀ i, ControlledFill (W i) (s i) K B (M i) (Z i)) :
    ∃ C, NN C ∧ Through K C B δ ∧ ∀ i, Fills (W i) (s i) C (M i) (Z i) := by
  unfold ControlledFill at e
  choose F _ eq a using e
  obtain ⟨C,b,v,c⟩ := collect h hs u eq
  exact ⟨C,b,v,fun i => (a i).extend (hd _) le_rfl (c _) b Set.Subset.rfl⟩

theorem Solo.family (h : Budget K B) (hs : Tendsto s cofinite (𝓝 0)) (hd : ∀ i, 0≤s i)
    (u : ∀ i, s i≤δ) (e : ∀ i, Solo.ControlledFill (W i) (s i) K B (M i) (Z i)) :
    ∃ C, NN C ∧ Through K C B δ ∧ ∀ i, Solo.Fills (W i) (s i) C (M i) (Z i) := by
  unfold Solo.ControlledFill at e
  choose F _ eq a using e
  obtain ⟨C,b,v,c⟩ := collect h hs u eq
  exact ⟨C,b,v,fun i => (a i).extend (hd _) le_rfl (c _) b Set.Subset.rfl⟩


end HaefligerThurston.Fourier.Edge
