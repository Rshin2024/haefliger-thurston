import FourierLightPrice
/-!
# Right-normalized representatives are determined by the coinvariant class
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


variable {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {x : Chain (Space ι) (p+1)}


open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired Wall.Tuples.Tensor
open Coords
variable {G : Type} [Group G] {z y : Col I G}


lemma normal_atList (i : I) (l : List G) :
    Round.normalizer I G (atList i l) = atList i (normal l) := by
  by_cases u : Clear l
  · exact Round.atom (I:=I) (G:=G) (i,⟨l,u⟩)
  · rw [at_removed _ u,map_zero,at_removed _ (mt (clear_norm _).mp u)]

lemma normal_shift (g : G) (z : Col I G) :
    Round.normalizer I G (shift g z) = Round.normalizer I G z := by
  apply pin_eq (f:=(Round.normalizer I G).comp (shift g)) (g:=Round.normalizer I G)
  rintro ⟨i,⟨l,e⟩⟩ _
  change Round.normalizer _ _ (shift g (atList i l)) = Round.normalizer _ _ (atList i l)
  rw [move_list,normal_atList,normal_atList,normal,normal,Tuples.normalize_mul]

lemma normal_class (h : classes y=classes z) :
    Round.normalizer I G y=Round.normalizer I G z := by
  have e := (Paired.translations I G).q_zero (y-z)
  have w : y-z∈(Paired.translations I G).relations := e.mp (by
    change classes (y-z)=0
    rw [map_sub,h,sub_self])
  have a : (Paired.translations I G).relations ≤ (Round.normalizer I G).ker := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨g,u,rfl⟩
    apply AddMonoidHom.mem_ker.mpr
    rw [map_sub,sub_eq_zero]
    exact normal_shift _ _
  exact sub_eq_zero.mp (by rw [←map_sub];exact AddMonoidHom.mem_ker.mp (a w))

variable {U : Set (Lifts ι)} {Y Z' : Col Unit (Actual ι)}

omit [DecidableEq ι] [Nonempty ι] in
lemma centered (e : Terms (Seed.centered U n) m Y) :
    Round.normalizer Unit (Actual ι) Y=Y := by
  induction e with
  | zero => exact map_zero _
  | single h =>
    obtain ⟨a,_,b,_,rfl⟩ := h
    rw [normal_atList,normal,normalize_fixed (by rw [Seed.last_hom,b,map_one])]
  | neg _ ih => rw [map_neg,ih]
  | add _ _ ih ik => rw [map_add,ih,ik]
  | enlarge _ _ ih => exact ih

omit [DecidableEq ι] [Nonempty ι] in
lemma unique {V : Set (Lifts ι)} (e : Terms (Seed.centered U n) m Y)
    (f : Terms (Seed.centered V k) r Z') (h : classes Y=classes Z') :
    Y=Z' := (centered e).symm.trans ((normal_class h).trans (centered f))

end Light

end HaefligerThurston.Fourier.Tower
