import FourierEdgeSplit
/-!
# Exact support accounting for the product triangle and the remaining edge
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


def core (E : Set (Graph.Ω ι)) (ε : ℝ) :=
  {x | ∀ y z : Space ι, project y=x → ‖z-y‖≤ε → project z∈E}

lemma core_margin (h : Margin ε E V) : Margin (2*(ε/3)) (core E (ε/3)) V := by
  intro x y hx hy a b ha hb
  let z : Deck ι := ⟨y-a,period_fiber ha.symm⟩
  rw [←project_deck z]
  apply h hx
  have e : z.val+b-x=(b-a)+(y-x) := by change y-a+b-x=_;abel
  rw [e]
  exact (norm_add_le _ _).trans (by linarith)

lemma ratio_fixed {p q : Point 1→Actual ι}
    (e : ∀ t, (torus ι).ρ (u t)=Graph.normalizeAt p t)
    (f : ∀ t, (torus ι).ρ (v t)=Graph.normalizeAt q t)
    (s : Graph.Same E p q) (ha : d*A 1≤1/4)
    (x : Graph.Controlled d A u) (y : Graph.Controlled d A v)
    (h : d*A 1≤ε/3) (t : Point 1) :
    Fixed (core E (ε/3)) (ratio u v t) := by
  intro z hz
  let b := action (v t)⁻¹ z
  have b₀ : ‖b-z‖≤ε/3 := ((show Bound d A (v t) from y.slice t).reverse z).trans h
  have b₁ : project b ∈ E := hz z b rfl b₀
  have b₂ : action (u t) b=action (v t) b := by
    apply Graph.Sheet.lift_eq (Graph.Sheet.close ((x.slice t 1).trans ha))
      (Graph.Sheet.close ((y.slice t 1).trans ha))
    rw [e,f]
    exact s.norm _ b₁ t
  change action (u t) b=z
  rw [b₂]
  exact (v t).val.apply_symm_apply z

lemma close_pair (y : Graph.Controlled d A v) (h : d*A 1≤ε/3) (t t' : Point 1)
    (x : Space ι) : ‖action (v t*(v t')⁻¹) x-x‖≤2*(ε/3) := by
  let p := action (v t')⁻¹ x
  have a := (show Bound d A (v t') from y.slice t').reverse x
  have b := (show Bound d A (v t) from y.slice t).direct p
  change ‖action (v t) p-x‖≤_
  exact (norm_sub_le_norm_sub_add_norm_sub _ p _).trans (by
    change ‖p-x‖≤_ at a
    linarith)

theorem joined_same (y : Graph.Controlled d A v) (h : d*A 1≤ε/3)
    (he : 0<ε) (m : Margin ε E V)
    (a : ∀ t, Fixed (core E (ε/3)) (ratio u v t)) :
    Graph.Same V (view (joined u v)) (view (v ∘ bary leftAxis)) := by
  intro x hx s t
  obtain ⟨z,rfl⟩ := (project_quotient ι).surjective x
  have v₀ := (core_margin m).includes (by positivity) hx
  have v₁ := core_margin m hx (close_pair y h (bary leftAxis s) (bary leftAxis t) z)
  rw [relative,relative,joined,joined,mul_inv_rev,←mul_assoc,mul_assoc (ratio u v _),
    action_mul,Function.comp_apply,(a _).inv _ v₀,action_mul,Function.comp_apply,
    a _ _ v₁]
  rfl


end HaefligerThurston.Fourier.Edge
