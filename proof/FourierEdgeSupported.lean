import FourierEdgePrism
/-!
# Filling any lifted edge fixed on an exterior, with all costs chosen beforehand
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

variable {u v : Point 1→Lifts ι}



lemma NN.sup (h : NN A) (B : ℕ→ℝ) : NN (A⊔B) := fun r => (h r).trans (le_max_left ..)

lemma ready (ha : NN A) : ∀ᶠ d : ℝ in 𝓝[>] 0, Ready d A := by
  filter_upwards [positive,unit,paid (A 1) (by norm_num : (0:ℝ)<1/2),
    paid (mixCost 2 A 1) (by norm_num : (0:ℝ)<1/2)] with d hd hu e l using
    ⟨ha,hd.le,hu,e,l⟩

theorem reduce (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) :
    ∃ B, NN B ∧ ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ E : Set (Graph.Ω ι),
    ∀ u : Point 1→Lifts ι, Graph.Controlled d A u → u (corner 0)=1 →
    (∀ t, Fixed E (u t)) →
      Fills E d B 2 (plot u-edge (u (corner 1))) := by
  let C := A⊔mixCost 1 A
  have hc : NN C := ha.sup _
  refine ⟨triCost (crossCost C),tri_nn (cross_nn hc),?_⟩
  filter_upwards [positive,paid (C 1) (by norm_num : (0:ℝ)<1/2),ready (cross_nn hc)]
    with d hd h q
  intro E u x y e
  have l : d*A 1 ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left (le_sup_left (a:=A 1) (b:=mixCost 1 A 1)) hd.le).trans h
  obtain ⟨v,f⟩ := line_control (g:=u (corner 1)) (x.slice _) (e _) ha hd.le l
  exact straighten (controlled_change le_sup_left hd.le x)
    (controlled_change le_sup_right hd.le v) e f hc h q
    (by rw [line,corner_blend];exact y) (by rw [line,corner_blend];rfl)

theorem supported (ι : Type) [Fintype ι] [Nonempty ι] (ha : NN A) (he : 0<ε) :
    ∃ (M : ℕ) (K B : ℕ→ℝ), Budget K B ∧
      ∀ᶠ δ : ℝ in 𝓝[>] 0, ∀ E V : Set (Graph.Ω ι), Margin ε E V →
      ∀ u : Point 1→Lifts ι, Graph.Controlled (δ^18) A u → u (corner 0)=1 →
      (∀ t, Fixed E (u t)) → ControlledFill V δ K B M (plot u) := by
  obtain ⟨M,K,B,b,f⟩ := fill_line ι ha he
  obtain ⟨C,_,h⟩ := reduce ι ha
  refine ⟨M+2,K,B⊔C,⟨b.positive,b.nn.sup _⟩,?_⟩
  filter_upwards [positive,unit,f,small_power.eventually h] with δ hd hu e r
  intro E V v u x y g
  have t := e _ _ v (u (corner 1)) (g _) (x.slice _)
  have o := r V u x y (fun t => (g t).down (v.includes he.le))
  have w := t.add o (pow_nonneg hd.le 18) (pow_le_of_le_one hd.le hu (by decide))
  rwa [add_sub_cancel] at w


end HaefligerThurston.Fourier.Edge
