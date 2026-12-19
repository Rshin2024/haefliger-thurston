import FourierRootAffine
import RapidChange
/-!
# After expanding the prescribed strip, all vertex ratios in each fixed finite input are small
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

open ThinArray
open Placement.Linear (ordinary linearMap slots family changed readSlots)
open Placement.Linear.Model (gen red)
open Tower.Light.Samples
variable {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {α β γ : Weight ℕ} {x : ThinArray.Chains γ D P n}
  {e : (D×P) ≃L[ℝ] Space ι}

lemma close_vertices (e : (D×P)≃L[ℝ]Space ι) (v : ThinArray.Simplex γ D P n) :
    ∀ᶠ i in atTop, Stairs.Close (Rapid.linearChange (expand e γ i) ∘ Stairs.vertices (v.val i)) := by
  obtain ⟨w,k⟩ := v.property
  rw [←Nat.cofinite_eq_atTop]
  let c := fun i => min (γ.val i) (w.val i)
  have p (i) : |c i|≤w.val i := by
    unfold c
    rw [abs_of_nonneg (le_min (γ.positive i).le (w.nonneg i))]
    exact min_le_right _ _
  have a (j : Fin (n+1)) := Rapid.linear_both e
    (ThinArray.stretch_both p (k.slice (fun _ => corner j)).decay)
  apply eventually_all.mpr
  intro j
  apply eventually_all.mpr
  intro l
  have b := (a j).mul (a l).inv w.nonneg
  filter_upwards [w.faster.eventually_le,Rapid.rate_little w.diverge (Rapid.gauge_sub.mp b.1 1)
    (by norm_num : (0:ℝ)<1/4)] with i u h
  change Rapid.gauge (Rapid.linearChange e (Rapid.linearChange (stretch D P (c i))
    ((v.val i).val (corner j))) * (Rapid.linearChange e (Rapid.linearChange
      (stretch D P (c i)) ((v.val i).val (corner l))))⁻¹) 1≤1/4 at h
  rw [show c i=γ.val i from min_eq_left u] at h
  exact h

def model (x : ThinArray.Chains γ D P n) :=
  (family γ D P).clean ((family γ D P).insert n x)

lemma model_generator (v : ThinArray.Simplex γ D P n) :
    model (generator v)=red (M:=family γ D P) v := by
  unfold model
  change (family γ D P).clean ((family γ D P).insert n
    (Placement.Linear.Model.basis (M:=family γ D P) v))=_
  rw [Placement.Linear.Model.insert_basis,Placement.Linear.Model.clean_gen]

theorem vertex (e : (D×P)≃L[ℝ]Space ι) (v : ThinArray.Simplex γ D P n) (hn : 0<n) :
    ∀ᶠ i in atTop, ∀ L : Space ι≃L[ℝ]Space ι,
      readAt L (lift n (Tail.Bar.push (chart e γ i) (bar (Stairs.vertices (v.val i))))) =
      readAt L ((linearMap (expand e γ i)).linear
        ((slots γ D P).eval (model (ThinArray.straighten n (generator v))) i)) := by
  have a := v.thin
  rw [Nat.cofinite_eq_atTop] at a
  filter_upwards [close_vertices e v,a] with i g p
  intro L
  rw [chart_eq,ThinArray.straighten_gen,model_generator]
  change _=readAt L ((linearMap (expand e γ i)).linear
    ((Placement.Linear.evaluate γ D P i).linear (red (M:=family γ D P) (v.sweep high))))
  rw [Placement.Linear.Model.Map.linear_red]
  change _=readAt L ((linearMap (expand e γ i)).linear
    (red (M:=ordinary (D×P)) (Prism.sweep (v.val i) high)))
  rw [Prism.sweep_high p]
  exact lift_affine _ _ p.vertices (v.val i).based g hn


end HaefligerThurston.Fourier.Root
