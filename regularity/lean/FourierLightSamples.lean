import FourierLightPieces
import TailEdge
/-!
# Evaluation of a bar cycle along a family of eventually multiplicative maps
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


def Law (u : ℕ→G→H) := ∀ g h, ∀ᶠ j in atTop, u j (g*h)=u j g*u j h

lemma Law.one (v : Law u) : ∀ᶠ j in atTop, u j 1=1 := by
  filter_upwards [v 1 1] with j h
  rw [one_mul] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

lemma Law.inv (v : Law u) (g : G) : ∀ᶠ j in atTop, u j (g⁻¹)=(u j g)⁻¹ := by
  filter_upwards [v g g⁻¹,v.one] with j h w
  rw [mul_inv_cancel,w] at h
  exact eq_inv_of_mul_eq_one_right h.symm

lemma Law.ratio (v : Law u) (g h : G) : ∀ᶠ j in atTop, u j (g*h⁻¹)=u j g*(u j h)⁻¹ := by
  filter_upwards [v g h⁻¹,v.inv h] with j e w
  rw [e,w]

lemma Law.shift (v : Law u) (g : G) (x : Normal G) :
    ∀ᶠ j in atTop, induced (u j) ((translations G).op g x) =
      (translations H).op (u j g) (induced (u j) x) := by
  induction x using normal_induction with
  | zero => simp
  | neg x ih =>
    filter_upwards [ih] with j e
    simp only [map_neg,e]
  | add x y ih ik =>
    filter_upwards [ih,ik] with j e b
    simp only [map_add,e,b]
  | init a l =>
    have e : ∀ᶠ j in atTop, ∀ t∈(a::l).toFinset, u j (t*g)=u j t*u j g :=
      (eventually_all_finset _).mpr (fun t _ => v t g)
    filter_upwards [e] with j h
    change induced _ (induced _ _) = induced _ (induced _ _)
    simp only [induced_simplex,List.map_map]
    exact congrArg Tuples.simplex (List.map_congr_left
      (fun x hx => h x (List.mem_toFinset.mpr hx)))

lemma Law.zero (v : Law u) {x : Normal G} (w : proj G x=0) :
    ∀ᶠ j in atTop, proj H (induced (u j) x)=0 := by
  have e := ((translations G).q_zero x).mp w
  clear w
  induction e using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih =>
    filter_upwards [ih] with j a
    simp only [map_neg,a,neg_zero]
  | add _ _ _ _ ih ik =>
    filter_upwards [ih,ik] with j a b
    simp only [map_add,a,b,add_zero]
  | mem _ h =>
    obtain ⟨g,z,rfl⟩ := h
    filter_upwards [v.shift g z] with j a
    rw [map_sub,a,map_sub,proj_invariant,sub_self]

lemma Law.cycle (v : Law u) {x : Normal G} (w : diff G (proj G x)=0) :
    ∀ᶠ j in atTop, (translations H).q (Tuples.d _ (induced (u j) x)) = 0 := by
  filter_upwards [v.zero (x:=Tuples.d _ x) w] with j h
  rw [induced_chain];exact h

lemma representatives {x : Tail.Bar G} (w : x∈grade G n) :
    ∃ (m : ℕ) (P : Finset G) (y : Normal G), Terms (Tuples.atom (P:Set G) n) m y ∧ proj G y=x := by
  induction w using AddSubgroup.closure_induction with
  | zero => exact ⟨0,∅,0,.zero,map_zero _⟩
  | neg _ _ ih =>
    obtain ⟨m,F,y,h,rfl⟩ := ih
    exact ⟨m,F,-y,h.neg,map_neg _ _⟩
  | add _ _ _ _ ih ik =>
    obtain ⟨m,F,y,h,rfl⟩ := ih
    obtain ⟨r,L,z,g,rfl⟩ := ik
    refine ⟨m+r,F∪L,y+z,Terms.add (h.relax ?_) (g.relax ?_),map_add _ _ _⟩
    · rintro _ ⟨l,a,b,rfl⟩
      exact ⟨l,a,fun _ e => Finset.mem_union_left _ (b _ e),rfl⟩
    · rintro _ ⟨l,a,b,rfl⟩
      exact ⟨l,a,fun _ e => Finset.mem_union_right _ (b _ e),rfl⟩
  | mem _ h =>
    obtain ⟨l,e,rfl⟩ := h
    exact ⟨1,l.toFinset,Tuples.simplex l,.single ⟨_,e,fun _ i => List.mem_toFinset.mpr i,rfl⟩,rfl⟩

end Samples
end Light

end HaefligerThurston.Fourier.Tower
