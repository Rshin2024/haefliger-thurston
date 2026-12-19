import FourierEdgeMargin
/-!
# Separating a marked difference by one controlled triangle, preserving a support margin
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



def joinedCost (A : ℕ→ℝ) :=
  crossCost A ⊔ Graph.mulCost (crossCost (normalCost A)) (crossCost A)

lemma joined_nn (h : NN A) : NN (joinedCost A) := (cross_nn h).sup _

lemma joined_bound (y : Graph.Controlled d A v) (r : Graph.Controlled d (normalCost A) (ratio u v))
    (ha : NN A) (hd : 0≤d) (hu : d≤1) :
    Graph.Controlled d (joinedCost A) (joined u v) :=
  controlled_change le_sup_right hd ((r.pull rightAxis).mul (y.pull leftAxis)
    (cross_nn ha) hu)

lemma base {p : Point 1→Actual ι}
    (a : ∀ t, (torus ι).ρ (u t)=Graph.normalizeAt p t)
    (x : Graph.Controlled d A u) (h : d*A 1≤1/4) : u (corner 0)=1 := by
  apply (torus ι).small_injective _ (Graph.Sheet.close ((x.slice _ 1).trans h)) (small_one _)
  rw [a,Graph.normalizeAt,mul_inv_cancel,map_one]

lemma as_plot {p : Point 1→Actual ι} (a : ∀ t, (torus ι).ρ (u t)=Graph.normalizeAt p t) :
    plot u=item p := by
  have e : view u=Graph.normalizeAt p := funext a
  rw [plot,e,normalized]

theorem separate (ι : Type) [Fintype ι] (ha : NN A) (he : 0<ε) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, ∀ E V : Set (Graph.Ω ι), Margin ε E V →
    ∀ z : Graph.Chains ι, Graph.Marked E d A 1 z →
    ∃ u : Point 1→Lifts ι, Graph.Controlled d (normalCost A) u ∧ u (corner 0)=1 ∧
      (∀ t, Fixed (core E (ε/3)) (u t)) ∧
      Fills V d (normalCost (joinedCost A)) 1 (z-plot u) := by
  filter_upwards [positive,unit,paid (A 1) (by norm_num : (0:ℝ)<1/4),
    paid (A 1) (by positivity : 0<ε/3),paid (joinedCost A 1) (by norm_num : (0:ℝ)<1/2)]
    with d hd hu h e t
  rintro E V m z ⟨F,H,⟨⟨u,a,x⟩,⟨v,b,y⟩,f⟩,rfl⟩
  have hp := base a x h
  have hq := base b y h
  have hi := y.inverse ha hd.le hu (h.trans (by norm_num))
  have c : Graph.Controlled d (normalCost A) (ratio u v) := x.mul hi (fee_nn ha) hu
  have fixed := ratio_fixed a b f h x y e
  refine ⟨_,c,by rw [ratio,hp,hq,inv_one,mul_one],fixed,?_⟩
  have g := joined_bound y c ha hd.le hu
  have w := controlled_change (B:=joinedCost A) le_sup_left hd.le (y.pull leftAxis)
  have mark := mark (normalize g (joined_nn ha) hd.le hu t)
    (normalize w (joined_nn ha) hd.le hu t) (joined_same y e he m fixed)
  change Graph.Marked _ _ _ _ (plot (joined u v)-plot (v ∘ bary leftAxis)) at mark
  rw [repeated,sub_zero] at mark
  have j := (Fills.single mark (joined_face (hp.trans hq.symm))).neg
  rw [as_plot a,as_plot b,item_sample,item_sample] at j
  rw [Diagram.Grid.mark,AddMonoidHom.sub_apply]
  unfold Localize.actual at j
  convert j using 1
  abel


end HaefligerThurston.Fourier.Edge
