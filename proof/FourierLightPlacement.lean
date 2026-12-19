import FourierLightStage
import ChainFamily
/-!
# The recovered normalized representative at every sufficiently late prescribed level
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open AffinePlot AffinePlot.Stairs
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {A W T : ℝ} {p m b N : ℕ}

open Tail.Bar
variable {G H : Type} [Group G] [Group H] {l : ℕ→ℕ}

namespace Samples
variable {P : Finset G} {u : ℕ→G→H}

variable {a : ℕ→G→Pieces ι}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℕ→G→Rapid.Diff E} {e : E ≃L[ℝ] Space ι}


omit [Group G] [Group H] in
lemma agree {a b : ℕ→G→H} (h : ∀ g, ∀ᶠ j in atTop, a j g=b j g) (y : Normal G) :
    ∀ᶠ j in atTop, induced (a j) y=induced (b j) y := by
  induction y using normal_induction with
  | zero => simp
  | neg _ ih => filter_upwards [ih] with j e;rw [map_neg,map_neg,e]
  | add _ _ ih ik => filter_upwards [ih,ik] with j e f;rw [map_add,map_add,e,f]
  | init x l =>
    have u : ∀ᶠ j in atTop, ∀ g∈(x::l).toFinset, a j g=b j g :=
      (eventually_all_finset _).mpr (fun g _ => h g)
    filter_upwards [u] with j w
    rw [induced_simplex,induced_simplex,List.map_congr_left
      (show ∀ g∈x::l, a j g=b j g from fun _ hg => w _ (List.mem_toFinset.mpr hg))]

structure Placement (ι : Type) [Fintype ι] (l : ℕ→ℕ)
    (F : ℕ→G→Rapid.Diff E) (z : Tail.Bar G) (n : ℕ) where
  e : E ≃L[ℝ] Space ι
  m : ℕ
  r : ℕ
  S : ℕ→Set (Pieces ι)
  rows : ℕ→Normal (Pieces ι)
  chain : Normal G
  classOf : proj G chain=z
  input : FamilyInput (Seed.tail l r) S n m rows
  exact : ∀ᶠ i in atTop, induced (localGroup ι).subtype (rows i) =
    induced (map e F (i+r)) chain

omit [DecidableEq ι] [Nonempty ι] in
theorem Bounded.place (h : Bounded l F) (d : E ≃L[ℝ] Space ι) {z : Tail.Bar G}
    (hz : z∈grade G n) (he : diff G z=0) : Nonempty (Placement ι l F z n) := by
  obtain ⟨e,y,hg,hc,rfl⟩ := h.reduce d hz he
  obtain ⟨m,r,P,x,w,a⟩ := (h.fast e).input hg hc
  refine ⟨e,m,r,_,_,induced (active (h.law e)).subtype x,?_,a,?_⟩
  · rw [←push_proj,w]
  · have u := agree (a:=fun j => (localGroup ι).subtype ∘ read (h.law e) j)
      (b:=fun j => map e F j ∘ (active (h.law e)).subtype) (read_val _) x
    filter_upwards [(tendsto_add_atTop_nat r).eventually u] with i hi
    rw [Seed.tail,evaluate,induced_comp,induced_comp]
    exact hi

open Localize
variable {z : Tail.Bar G}

omit [FiniteDimensional ℝ E] in
theorem Placement.output (a : Placement ι l F z n) (hn : 0<n) (hd : n≤Fintype.card ι) :
    ∃ (q : Pass.Solution (Prefix.Phase.standard ι)) (k : ℕ)
      (w : Seed.Result q (Seed.tail (Seed.tail l a.r) k) (Seed.tail (Light.original a.rows) k) a.m),
      q.plan.d=n ∧ quantitative w.input.trace w.levels a.m ∧
      ∀ b, actions ι n≤b → ∀ ε : ℝ, 0<ε →
      ∃ R : Gauge.Rates, R.small≤ε ∧ ∀ d : ℝ, 0<d → ∀ᶠ j in atTop,
      Valid w b R d j ∧
      induced (localGroup ι).subtype (a.rows (j+k)) =
        induced (map a.e F (j+k+a.r)) a.chain := by
  obtain ⟨q,hq,g⟩ := Localize.simultaneous ι _ hn hd
  obtain ⟨k,w,t,y⟩ := g _ _ a.input.levels _ a.input.small _
    a.input.lifted a.input.closed (Eventually.of_forall a.input.supported)
  refine ⟨q,k,w,hq,t,fun b hb ε he => ?_⟩
  obtain ⟨R,hR,f⟩ := y b hb ε he
  exact ⟨R,hR,fun d hd => (f d hd).and ((tendsto_add_atTop_nat k).eventually a.exact)⟩

end Samples
end Light

end HaefligerThurston.Fourier.Tower
