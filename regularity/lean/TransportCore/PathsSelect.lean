import TransportCore.PathsNatural

/-!
# The ordered selection of vertices on a path

The auxiliary source j has a pending arrow a. Until the next chosen
old object is met we compose each old arrow on the left of a. Upon a
hit we emit a, leave the new source at that chosen vertex, and reset
the pending arrow to the identity. A repeated vertex therefore inserts
the unit exactly. After the last hit we take the right augmentation.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp
open scoped Classical

variable {I J K M V A : Type} [AddCommGroup M] [AddCommGroup V] [Ring A]
  {D : DGA A} {L : Shape D}

def pass : A →+ (A →+ V) →+ (A →+ V) where
  toFun a := before (AddMonoidHom.mulLeft a)
  map_zero' := by
    apply AddMonoidHom.ext
    intro f
    apply AddMonoidHom.ext
    intro b
    change f (0*b) = 0
    rw [zero_mul,map_zero]
  map_add' := by
    intro a b
    apply AddMonoidHom.ext
    intro f
    apply AddMonoidHom.ext
    intro c
    change f ((a+b)*c) = f (a*c)+f (b*c)
    rw [add_mul,map_add]

def stop (D : DGA A) (keep : J → Prop) (j : J) : M →+ A →+ Chain J K M where
  toFun z := (scale (gate K keep j z)).comp D.e.toAddMonoidHom
  map_zero' := by
    apply AddMonoidHom.ext;intro a
    change D.e a • gate K keep j (0:M) = 0
    rw [map_zero,smul_zero]
  map_add' := by
    intro z w
    apply AddMonoidHom.ext;intro a
    change D.e a • gate K keep j (z+w) = D.e a • gate K keep j z + D.e a • gate K keep j w
    rw [map_add,smul_add]

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M) (π : J → I) (keep : J → Prop)

def routeOne (j : J) (hit : I → Prop) (r : Chain I K M →+ Chain J K M) :
    Chain I K M →+ A →+ Chain J K M :=
  let f := (E.prepend j).flip.comp r
  E.fold (fun i => if hit i then f.comp (root K i) else stop D keep j)
    (fun i => if hit i then (after f).comp (E.prepend i) else 0)
    (fun i => if hit i then 0 else pass)

def route : List J → J → Chain I K M →+ A →+ Chain J K M
  | [], j => E.routeOne keep j (fun _ => False) 0
  | y::ys, j => E.routeOne keep j (fun i => π y = i)
      ((AddMonoidHom.eval 1).comp (route ys y))

def via (j : J) (ys : List J) : A →+ Chain I K M →+ Chain J K M :=
  (E.route π keep ys j).flip

lemma via_nil_root (i : I) (j : J) (a : A) (z : M) :
    E.via π keep j [] a (root K i z) = D.e a • gate K keep j z := by
  change E.route π keep [] j (root K i z) a = _
  rw [route,routeOne,E.fold_root,ite_eq_right (by simp)];rfl

lemma via_nil_prepend (i : I) (j : J) (a b : A) (v : Chain I K M) :
    E.via π keep j [] a (E.prepend i b v) = E.via π keep j [] (b*a) v := by
  change E.route π keep [] j (E.prepend i b v) a = E.route π keep [] j v (b*a)
  rw [route,routeOne,E.fold_prepend,ite_eq_right (by simp),ite_eq_right (by simp),
    AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,zero_add];rfl

lemma via_hit_root (j y : J) (ys : List J) (a : A) (z : M) :
    E.via π keep j (y::ys) a (root K (π y) z) =
    E.prepend j a (E.via π keep y ys 1 (root K (π y) z)) := by
  change E.route π keep (y::ys) j (root K (π y) z) a = _
  rw [route,routeOne,E.fold_root,ite_eq_left rfl];rfl

lemma via_miss_root {i : I} {y : J} (e : π y ≠ i) (j : J) (ys : List J) (a : A) (z : M) :
    E.via π keep j (y::ys) a (root K i z) = D.e a • gate K keep j z := by
  change E.route π keep (y::ys) j (root K i z) a = _
  rw [route,routeOne,E.fold_root,ite_eq_right e];rfl

lemma via_hit_prepend (j y : J) (ys : List J) (a b : A) (v : Chain I K M) :
    E.via π keep j (y::ys) a (E.prepend (π y) b v) =
    E.prepend j a (E.via π keep y ys 1 (E.prepend (π y) b v)) := by
  change E.route π keep (y::ys) j (E.prepend (π y) b v) a = _
  rw [route,routeOne,E.fold_prepend,ite_eq_left rfl,ite_eq_left rfl,AddMonoidHom.zero_apply,
    AddMonoidHom.zero_apply,add_zero];rfl

lemma via_miss_prepend {i : I} {y : J} (e : π y ≠ i) (j : J) (ys : List J) (a b : A)
    (v : Chain I K M) :
    E.via π keep j (y::ys) a (E.prepend i b v) = E.via π keep j (y::ys) (b*a) v := by
  change E.route π keep (y::ys) j (E.prepend i b v) a = E.route π keep (y::ys) j v (b*a)
  rw [route,routeOne,E.fold_prepend,ite_eq_right e,ite_eq_right e,
    AddMonoidHom.zero_apply,AddMonoidHom.zero_apply,zero_add];rfl

lemma via_skip {i : I} {ys : List J} (h : ∀ y ∈ ys, π y ≠ i) (j : J) (a b : A)
    (v : Chain I K M) :
    E.via π keep j ys a (E.prepend i b v) = E.via π keep j ys (b*a) v := by
  cases ys with
  | nil => rw [E.via_nil_prepend]
  | cons y ys => rw [E.via_miss_prepend π keep (h y (by simp))]

lemma via_hit {p : Key I K} {y : J} (e : π y = p.1) (j : J) (ys : List J) (a : A) (z : M) :
    E.via π keep j (y::ys) a (single p z) =
      E.prepend j a (E.via π keep y ys 1 (single p z)) := by
  rcases p with ⟨i,l⟩
  change π y = i at e
  subst i
  cases l with
  | nil => exact E.via_hit_root π keep _ _ _ _ _
  | cons t l =>
    obtain ⟨k,i⟩ := t
    have b := E.via_hit_prepend π keep j y ys a (E.atom k) (single (i,l) z)
    rw [E.prepend_single] at b
    exact b

end Alphabet
end FiniteOrderTools.Paths
