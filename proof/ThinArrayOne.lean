import ThinArrayFactor
import TailHomology

/-!
# Integral reduced homology in degree one for the thin tails

This supplies the actual first nontrivial `Tail.Bar.Vanishes` input to
the relative vertical calculation. The group has arbitrary proper
weights and arbitrary thin and passive dimensions.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Tail Tail.Bar Refinement Refinement.Tuples Summation

variable {G : Type} [Group G]

def firstBoundaries (G : Type) [Group G] : AddSubgroup (Bar G) :=
  (grade G 2).map (diff G)

def first (g : G) := QuotientAddGroup.mk' (firstBoundaries G) (gen [g,1])

lemma relation (g h : G) :
    diff G (gen [g*h,h,1]) = gen [h,1] - gen [g*h,1] + gen [g,1] := by
  have e := gen_translate [g,1] h
  simp only [List.map_cons,List.map_nil,one_mul] at e
  rw [diff_gen]
  simp only [faces_cons,faces_nil,map_zero,sub_zero,map_sub,prepend_word,raw_word,e]
  abel

lemma first_add (g h : G) : first (g*h) = first g + first h := by
  have he : QuotientAddGroup.mk' (firstBoundaries G) (diff G (gen [g*h,h,1])) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨_,gen_grade rfl,rfl⟩
  rw [relation,map_add,map_sub] at he
  unfold first
  symm
  exact sub_eq_zero.mp (by rw [← he]; abel)

lemma first_unit : first (1:G) = 0 := by
  rw [first,gen_degenerate (.repeated 1 []),map_zero]

lemma first_zero (h : Perfect G) (g : G) : first g = 0 := by
  obtain ⟨W,e⟩ := h g
  rw [← e]
  have ha := Local.primitive_word (c := fun _ _ => 0) (f := first)
    first_unit (fun x y => by rw [first_add,add_zero]) W
  have hb := Local.primitive_word (c := fun _ _ => 0)
    (f := fun _ : G => (0 : Bar G ⧸ firstBoundaries G))
    rfl (fun _ _ => by rw [add_zero,add_zero]) W
  exact ha.trans hb.symm

lemma vanishes_two_of_perfect (h : Perfect G) : Vanishes G 2 := by
  intro n hn hn' z hz _
  have ne : n = 1 := by omega
  subst n
  have le : grade G 1 ≤ firstBoundaries G := by
    apply (AddSubgroup.closure_le _).mpr
    rintro _ ⟨l,e,rfl⟩
    match l with
    | [] => simp at e
    | [_] => simp at e
    | [x,y] =>
      have hxy := gen_translate [x*y⁻¹,1] y
      simp only [List.map_cons,List.map_nil,inv_mul_cancel_right,one_mul] at hxy
      rw [hxy]
      exact (QuotientAddGroup.eq_zero_iff _).mp (first_zero h _)
    | _::_::_::_ => simp at e
  exact le hz

theorem vanishes_two {I : Type} (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Vanishes (tails a D P) 2 := vanishes_two_of_perfect (perfect a D P)

theorem first_homology {I : Type} (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Subsingleton (Homology (reduced (tails a D P)) 1) :=
  (vanishes_iff _ 2).mp (vanishes_two a D P) 1 (by decide) (by decide)

end HaefligerThurston.ThinArray
