import EvaluationPostCut
/-!
# Converting a pair in a variable stage ball to the unit-ball evaluation
-/
noncomputable section
namespace HaefligerThurston.Post
open Smooth Rapid Width Evaluation
open scoped ContDiff
abbrev Radius : Type := ↥(Set.Icc (1:ℝ) 2)
abbrev GroupOf (ι : Type) [Fintype ι] := Diff (Space ι)

namespace Radius
variable {ι : Type} [Fintype ι] [DecidableEq ι] (a : Radius)

lemma pos : 0 < a.val := zero_lt_one.trans_le a.property.1

def project (g : GroupOf ι) : Evaluation.Input ι := by
  classical
  let y := zoom a.val⁻¹ (inv_pos.mpr a.pos) g
  exact if h : Inside g.val a.val then
    ⟨y.val,Rapid.smooth y,Rapid.smooth y⁻¹,by
      intro x hx
      have he := zoom_inside (inv_pos.mpr a.pos) h
      rw [inv_mul_cancel₀ a.pos.ne'] at he
      exact he x (by simpa using hx)⟩
  else ⟨1,contDiff_id,contDiff_id,fun _ _ => rfl⟩

omit [DecidableEq ι] in
lemma project_eq {g : GroupOf ι} (h : Inside g.val a.val) :
    inputMap (a.project g) = zoom a.val⁻¹ (inv_pos.mpr a.pos) g := by
  unfold project
  dsimp only
  rw [dite_eq_left h]
  rfl

omit [DecidableEq ι] in
lemma project_mul {x y : GroupOf ι} (hx : Inside x.val a.val) (hy : Inside y.val a.val) :
    a.project (x*y) = (a.project x).comp (a.project y) := by
  have hh := hx.mul hy
  rw [max_self] at hh
  have he : inputMap (a.project (x*y)) = inputMap (a.project x) * inputMap (a.project y) := by
    rw [a.project_eq hh,a.project_eq hx,a.project_eq hy,map_mul]
  have hu : (a.project (x*y)).perm = ((a.project x).comp (a.project y)).perm :=
    congrArg Subtype.val he
  have unique (f g : Evaluation.Input ι) (he : f.perm = g.perm) : f = g := by
    cases f;cases g;simp_all only
  exact unique _ _ hu

def inward (u w : Param) (x y : GroupOf ι) : Batch ι :=
  ⟨fun b => if b then a.project y else a.project x,u,w⟩

def out (p : Batch ι) : Family ι →* GroupOf ι where
  toFun f := zoom a.val a.pos (f p)
  map_one' := map_one (zoom a.val a.pos)
  map_mul' _ _ := map_mul (zoom a.val a.pos) _ _

variable {a} {x y : GroupOf ι} {L r : ℕ} {M : ℝ} {u w : Param}

omit [DecidableEq ι] in
lemma out_original (hx : Inside x.val a.val) :
    a.out (a.inward u w x y) (original ι false) = x := by
  change zoom a.val a.pos (inputMap (a.project x)) = _
  rw [a.project_eq hx,zoom_back]

set_option maxHeartbeats 600000 in
lemma input_size (hx : Inside x.val a.val) (hm : gauge x r ≤ M) :
    Evaluation.Size r (2^r*M) (a.project x) := by
  apply Evaluation.Size.of_frechet
  have he := (zoom_in a.property.1 a.property.2 x r).trans
    (mul_le_mul_of_nonneg_left hm (by positivity))
  rw [←a.project_eq hx] at he
  exact (gauge_size (inputMap (a.project x)) r).mono le_rfl he

lemma both_size (hx : Inside x.val a.val) (hy : Inside y.val a.val)
    (hm : gauge x r ≤ M) (hk : gauge y r ≤ M) :
    ∀ b, Evaluation.Size r (2^r*M) ((a.inward u w x y).g b) := by
  intro b; cases b
  · exact input_size hx hm
  · exact input_size hy hk

lemma low (hx : Inside x.val a.val) (hy : Inside y.val a.val)
    (hm : gauge x L ≤ u.val^5) (hk : gauge y L ≤ u.val^5)
    (ht : 2^L*u.val ≤ 1) :
    Low (data (a.inward u w x y)) L := by
  apply sample_low
  intro b i z
  exact (both_size (u:=u) (w:=w) hx hy hm hk b i z).enlarge zero_le_one (by
    rw [show u.val^5=u.val*u.val^4 by ring,←mul_assoc]
    exact mul_le_of_le_one_left (pow_nonneg u.property.1.le _) ht)

lemma high (hx : Inside x.val a.val) (hy : Inside y.val a.val)
    (hm : gauge x r ≤ M) (hk : gauge y r ≤ M) :
    High (data (a.inward u w x y)) 1 r 0 ((u.val^4)⁻¹ * (2^r*M)) :=
  sample_size u w (both_size (u:=u) (w:=w) hx hy hm hk)

omit [DecidableEq ι] in
lemma expand_inside (hw : u.val ≤ w.val) (a : Radius)
    {g : GroupOf ι} (hg : Inside g.val (1+w.val+u.val)) :
    Inside (zoom a.val a.pos g).val (a.val + 4*w.val) := by
  apply inside_enlarge (zoom_inside a.pos hg)
  have e := mul_le_mul_of_nonneg_left hw a.pos.le
  nlinarith [a.property.2,w.property.1]

end Radius
end HaefligerThurston.Post
