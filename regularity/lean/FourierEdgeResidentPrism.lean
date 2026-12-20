import FourierEdgeResidentLine
/-!
# Straightening and triangle assembly entirely within the distinguished sheet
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

variable {u v : Point 1→Lifts ι}


variable [Nonempty ι]
lemma square_bound (x : Graph.Controlled d A u) (y : Graph.Controlled d A v)
    (e : ∀ t, Fixed E (u t)) (f : ∀ t, Fixed E (v t)) (ha : NN A)
    (l : d*A 1≤1/2) (w : Ready d (crossCost A)) (a : Fin 3→Point 1) (b : Fin 3→Bool) :
    Resident E d (triCost (crossCost A)) 2 (plot (square u v a b)) := by
  have he := controlled_blend (y:=fun i => layers u v (b i) ∘ bary a)
    (fun i => (layer_control x y _).pull a) w.low
  refine own he (fun t => ?_) (mix_nn 2 (cross_nn ha)) w.lower w.upper w.mix
  exact fixed (a:=fun i => layers u v (b i) (bary a t))
    (fun i => quiet_of l (layer_control x y _) _) (fun i => layer_fixed e f _ _) t

theorem straighten (x : Graph.Controlled d A u) (y : Graph.Controlled d A v)
    (e : ∀ t, Fixed E (u t)) (f : ∀ t, Fixed E (v t)) (ha : NN A)
    (l : d*A 1≤1/2) (w : Ready d (crossCost A))
    (h₀ : u (corner 0)=v (corner 0)) (h₁ : u (corner 1)=v (corner 1)) :
    Fills E d (triCost (crossCost A)) 2 (plot u-plot v) :=
  ⟨_,(Terms.single (square_bound x y e f ha l w
       ![corner 0,corner 1,corner 1] ![false,false,true])).sub
      (Terms.single (square_bound x y e f ha l w
       ![corner 0,corner 0,corner 1] ![false,true,true])),
    square_face (quiet_of l x) (quiet_of l y) h₀ h₁⟩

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
end Solo

end HaefligerThurston.Fourier.Edge
