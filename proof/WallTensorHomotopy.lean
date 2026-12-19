import WallTensorMark

/-! Contraction on the signed shuffle image. Only one of the
individual homotopies is applied in each summand. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Tensor
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {F G I J : Type} [Monoid F] [Monoid G] {n m k p : ℕ}
    {V : Type} [AddCommGroup V] {h : I → ℕ} {l : J → ℕ}


variable {x : Col I F} {y : Col J G} {a : Normal F} {b : Normal G}

variable {X : Matrix (shape F) h} {Y : Matrix (shape G) l} {s : Mark X} {t : Mark Y}
    (A : Contraction s) (B : Contraction t)


def bridge : Col I F →+ Col J G →+ Col (I × J) (F × G) where
  toFun x := merge l (A.H x) + s.eps x • ((merge l s.base).comp B.H)
  map_zero' := by simp
  map_add' x y := by
    apply AddMonoidHom.ext
    intro z
    simp only [AddMonoidHom.add_apply,AddMonoidHom.smul_apply,map_add,add_smul]
    abel

lemma bridge_eq (x : Col I F) (y : Col J G) :
    bridge A B x y = merge l (A.H x) y + s.eps x • merge l s.base (B.H y) := by
  rfl

def onImage := decode l (bridge A B)

lemma on_merge (x : Col I F) (y : Col J G) :
    onImage A B (merge l x y) = merge l (A.H x) y + s.eps x • merge l s.base (B.H y) := by
  rw [onImage,decode_merge,bridge_eq]

lemma on_base : onImage A B (mark s t).base = 0 := by
  rw [mark_base,on_merge,A.base,B.base,map_zero,map_zero,AddMonoidHom.zero_apply,
    smul_zero,add_zero]

lemma signed_eps (v : x ∈ graded (shape F) h n) (z : V) :
    sign _ n (s.eps x • z) = s.eps x • z := by
  cases n with
  | zero => rfl
  | succ n => rw [s.eps_positive v,zero_smul,map_zero]

lemma on_chain (v : x ∈ graded (shape F) h n) (y : Col J G) :
    differential X Y (onImage A B (merge l x y)) +
      onImage A B (differential X Y (merge l x y)) =
      merge l x y - (mark s t).eps (merge l x y) • (mark s t).base := by
  rw [on_merge,map_add,map_zsmul,boundary X Y (A.degree v),boundary X Y s.base_gr,
    s.base_d,map_zero,AddMonoidHom.zero_apply,zero_add,sign_zero,boundary X Y v,
    map_add,sign_natural,on_merge,on_merge,s.eps_d,zero_smul,add_zero,map_add, signed_eps v,
    mark_eps,mark_base,mul_smul,sign_succ]
  have a : merge l (X.d (A.H x)) y + merge l (A.H (X.d x)) y =
      merge l x y - s.eps x • merge l s.base y := by
    rw [←AddMonoidHom.add_apply,←map_add,A.contraction,map_sub,map_zsmul,
      AddMonoidHom.sub_apply,AddMonoidHom.smul_apply]
  have b : merge l s.base (Y.d (B.H y)) + merge l s.base (B.H (Y.d y)) =
      merge l s.base y - t.eps y • merge l s.base t.base := by
    rw [←map_add,B.contraction,map_sub,map_zsmul]
  rw [eq_sub_of_add_eq a,eq_sub_of_add_eq b,smul_sub,smul_sub]
  abel

end HaefligerThurston.Wall.Tuples.Tensor
