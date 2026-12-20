import FourierGaugeAdmits
/-!
# The actual barycentric section realizes the controlled vertex simplex
-/
noncomputable section
namespace HaefligerThurston.Fourier.Gauge
open Rapid AffinePlot AffinePlot.Sheets Smooth Prefix Prefix.Torus Prefix.Phase
open scoped Topology ContDiff NNReal Classical

variable {ι X Y : Type} [Fintype ι] {n m k j r K : ℕ}
  {a b c d ε : ℝ} {A B : ℕ → ℝ} {g h f v : Lifts ι}
  {S : Set (Space ι)} {R T : Rates} {γ : Setup ι} {p q u v' : Actual ι}

open Tower.Mix
variable [Nonempty ι] {F : Plots ι X} {H : Plots ι Y}

def sectionOf (f : X→Actual ι) := (Diagram.Torus.style ι).simplexFamily.pull f

omit [Nonempty ι] in
lemma section_formula {f : X→Actual ι} {w : Fin (m+1)→Lifts ι} {v : Fin (m+1)→X}
    (e : ∀ i, (torus ι).ρ (w i) = f (v i)) (t : Point m) (x : Space ι)
    (h : ∀ i j, ‖action (w i) x-action (w j) x‖ < 1/2) :
    (sectionOf f).value (Diagram.Bary.ofWeights v t) (project x) = project (linear w t x) := by
  have p := Diagram.Torus.section_apply w t x h
  simp_rw [e] at p
  rw [linear,mix_apply]
  exact p

theorem affine {f : X→Actual ι} (h : γ.cloud k (Set.range f)) (e : k≤γ.cutoff)
    (v : Fin (m+1)→X) (a : X) :
    ∃ g : Point m→Lifts ι, Tracks (sectionOf f) v g ∧
      (∀ t, Actor γ.sym (γ.rates k) (g t)) ∧
      Varies γ.scale ((γ.rates k).sectionCost m) g (pick (f a)) := by
  let w := fun i => pick (f (v i))
  have h₁ (i) : Pair γ.sym (γ.rates k) γ.scale (f (v i)) (f a) :=
    h _ ⟨_,rfl⟩ _ ⟨_,rfl⟩
  have hw (i) : Actor γ.sym (γ.rates k) (w i) := (h₁ i).left
  choose g eq using fun t : Point m => blend t (v:=w)
    (fun i => (hw i).small.trans ((γ.live e).trans (by norm_num)))
  refine ⟨g,?_,fun t => Actor.mix hw _ (eq _),?_⟩
  · intro t x
    rw [eq]
    exact section_formula (fun i => (h₁ i).projects.1) _ _
      (fun i j => (hw i).near (hw j) (γ.live e) _)
  · exact Varies.blend (v:=fun i _ => w i) (A:=(γ.rates k).pair)
      (fun i => Extension.const ((action_smooth _).sub (action_smooth _)) (h₁ i).diff) eq

theorem of_vertices {f : X→Actual ι} (h : γ.cloud k (Set.range f)) (e : k≤γ.cutoff) :
    Admits γ (k+1) (sectionOf f) := by
  have a := (γ.rates k).up
  refine ⟨fun _ x _ y => (h _ x _ y).up a γ.nonneg,?_⟩
  intro m v x
  obtain ⟨g,t,q,u⟩ := affine h e v x
  exact ⟨g,t,fun c => (q c).up a,u.mono γ.nonneg (fun _ =>
    (le_max_left _ _).trans (le_max_right _ _))⟩

end HaefligerThurston.Fourier.Gauge
