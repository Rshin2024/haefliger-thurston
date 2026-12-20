import FourierLightSamples
/-!
# Uniform finite-support control from arbitrarily small rapid readings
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


structure Fast (l : ℕ→ℕ) (a : ℕ→G→Pieces ι) : Prop where
  levels : Tendsto l atTop atTop
  preserves : Law a
  rapid : ∀ g, Rapid.Decays (fun j => (l j:ℝ)) (fun j => (a j g).val)

def pool (a : ℕ→G→Pieces ι) (P : Finset G) (j : ℕ) :=
  {g | ∃ x∈P, ∃ y∈P, g=a j x*(a j y)⁻¹}

omit [DecidableEq ι] [Nonempty ι] in
lemma Fast.short (u : Fast l a) (g : G) (r : ℕ) (h : 0<ε) :
    ∀ᶠ j in atTop, Rapid.gauge (a j g).val r ≤ exp (-ε*(l j:ℝ)) := by
  obtain ⟨C,_,w⟩ := Rapid.gauge_sub.mp (u.rapid g) r (2*ε) (by positivity)
  have b : Tendsto (fun j => (l j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp u.levels
  filter_upwards [(tendsto_exp_atTop.comp (b.const_mul_atTop h)).eventually_ge_atTop C] with j hj
  change C≤exp (ε*(l j:ℝ)) at hj
  apply (w j).trans
  exact (mul_le_mul_of_nonneg_right hj (exp_pos _).le).trans
    (by rw [←exp_add];exact le_of_eq (congrArg _ (by ring)))

omit [DecidableEq ι] [Nonempty ι] in
lemma Fast.scalar (u : Fast l a) (P : Finset G) : Scalar l (pool a P) := by
  intro r C h
  have e : ∀ᶠ j in atTop, ∀ x∈P, ∀ y∈P,
      Rapid.gauge (a j x*(a j y)⁻¹).val r ≤ exp (-C*(l j:ℝ)) := by
    apply (eventually_all_finset _).mpr
    intro x _
    apply (eventually_all_finset _).mpr
    intro y _
    filter_upwards [u.preserves.ratio x y,u.short (x*y⁻¹) r h] with j b f
    rwa [b] at f
  filter_upwards [e] with j g
  rintro _ ⟨x,hx,y,hy,rfl⟩
  exact g x hx y hy

def evaluate (a : ℕ→G→Pieces ι) (y : Normal G) (j : ℕ) := induced (a j) y

omit [Group G] [DecidableEq ι] [Nonempty ι] in
lemma measured {x : Normal G} (h : Terms (Tuples.atom (P:Set G) n) m x) (j : ℕ) :
    Terms (Light.simplex (pool a P j) n) m (evaluate a x j) := by
  apply h.change (induced (a j))
  rintro _ ⟨l,e,v,rfl⟩
  rw [induced_simplex]
  refine ⟨_,(List.length_map ..).trans e,?_,rfl⟩
  intro g hg f hf
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hg
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hf
  exact ⟨x,v _ hx,y,v _ hy,rfl⟩

omit [DecidableEq ι] [Nonempty ι] in
theorem Fast.input (u : Fast l a) {z : Tail.Bar G}
    (v : z∈grade G n) (e : diff G z=0) :
    ∃ (m r : ℕ) (P : Finset G) (x : Normal G), proj G x=z ∧
      FamilyInput (Seed.tail l r) (Seed.tail (pool a P) r) n m (Seed.tail (evaluate a x) r) := by
  obtain ⟨m,F,x,k,rfl⟩ := representatives v
  obtain ⟨r,f⟩ := eventually_atTop.mp (u.preserves.cycle e)
  refine ⟨m,r,F,x,rfl,u.levels.comp (tendsto_add_atTop_nat r),?_,fun j => measured k (j+r),
    fun j => f (j+r) (Nat.le_add_left ..)⟩
  intro r' C h
  exact (tendsto_add_atTop_nat r).eventually (u.scalar F r' C h)

end Samples
end Light

end HaefligerThurston.Fourier.Tower
