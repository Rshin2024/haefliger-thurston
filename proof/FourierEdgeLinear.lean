import FourierEdgePrices
/-!
# A uniform triangle list filling the affine edge of each supported small torus map
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

structure Budget (K B : ℕ→ℝ) : Prop where
  positive : ∀ r, 0<K r
  nn : NN B

def ControlledFill (V : Set (Graph.Ω ι)) (δ : ℝ) (K B : ℕ→ℝ) (M : ℕ) (z : Graph.Chains ι) :=
  ∃ C, NN C ∧ Through K C B δ ∧ Fills V δ C M z

lemma ControlledFill.add {K : ℕ→ℝ} {x y : Graph.Chains ι}
    (h : ControlledFill V δ K B n x) (u : Fills V d A m y)
    (hd : 0≤d) (e : d≤δ) :
    ControlledFill V δ K (B⊔A) (n+m) (x+y) := by
  obtain ⟨C,hc,p,a⟩ := h
  have q : NN (C⊔A) := fun i => (hc _).trans (le_max_left ..)
  refine ⟨C⊔A,q,?_,(a.extend (hd.trans e) le_rfl le_sup_left q Set.Subset.rfl).add
    (u.extend hd e le_sup_right q Set.Subset.rfl)⟩
  intro r h n hn
  rw [Pi.sup_apply,Pi.sup_apply,p _ h _ hn]

theorem fill_line (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) (he : 0<ε) :
    ∃ (M : ℕ) (K B : ℕ→ℝ), Budget K B ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ E V : Set (Graph.Ω ι), Margin ε E V →
      ∀ g : Lifts ι, Fixed E g → Bound (δ^18) A g →
        ControlledFill V δ K B M (edge g) := by
  obtain ⟨M,K,B,hK,hB,q⟩ := factor ι ha he
  refine ⟨M*6,condition K (M+3),triCost (rates B (M+3)),
    ⟨fun n => positive_limits hK _,tri_nn (rates_nn hB _)⟩,?_⟩
  filter_upwards [positive,q,ready_early B hK (M+3)] with δ hd e l
  intro E V m g h b
  obtain ⟨v,hv,rfl,u⟩ := e E V m g h b
  obtain ⟨C,hc,p,a⟩ := capped hB hd u
  exact ⟨_,tri_nn (rates_nn hc _),agrees p _,(product hc (l C hc p)
    (Nat.add_le_add_right hv 3) a).2.longer (Nat.mul_le_mul_right _ hv)⟩


end HaefligerThurston.Fourier.Edge
