import TransportCore.PathsCube

/-!
# Tensoring maps and homotopies with preceding axes

An odd map gets one minus sign at every vertical factor. Both
extension at fixed dimension and insertion of a final axis are used.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Finsupp Refinement

variable {A B : Type} [AddCommGroup A] [AddCommGroup B] {n : ℕ}

def along (odd : Bool) (f : A →+ B) (n : ℕ) : Grid n A →+ Grid n B :=
  liftAddHom fun c => (singleAddHom c).comp
    ((sign B (if odd then c.dim else 0)).comp f)

lemma along_single (o : Bool) (f : A →+ B) (c : Cell n) (a : A) :
    along o f n (single c a) = sign _ (if o then c.dim else 0) (single c (f a)) := by
  rw [along,liftAddHom_apply_single,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,sign_natural]
  rfl

def plain (f : A →+ B) := along false f
def odd (f : A →+ B) := along true f

lemma plain_single (f : A →+ B) (c : Cell n) (a : A) :
    plain f n (single c a) = single c (f a) := by rw [plain,along_single];rfl

lemma odd_single (f : A →+ B) (c : Cell n) (a : A) :
    odd f n (single c a) = sign _ c.dim (single c (f a)) := by rw [odd,along_single];rfl

lemma plain_H (f : A →+ B) (i : ℕ) (u : Grid n A) :
    plain f (n+1) (H i u) = H i (plain f n u) := by
  apply each_eq ((plain f _).comp (H i)) ((H i).comp (plain f _))
  intro c _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,H_one,plain_single,plain_single,H_one]

lemma plain_V (f : A →+ B) (i : ℕ) (u : Grid n A) :
    plain f (n+1) (V i u) = V i (plain f n u) := by
  apply each_eq ((plain f _).comp (V i)) ((V i).comp (plain f _))
  intro c _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,V_one,plain_single,plain_single,V_one]

lemma odd_H (f : A →+ B) (i : ℕ) (u : Grid n A) :
    odd f (n+1) (H i u) = H i (odd f n u) := by
  apply each_eq ((odd f _).comp (H i)) ((H i).comp (odd f _))
  intro c _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,H_one,odd_single,odd_single,
    sign_natural,H_one,dim_point]

lemma odd_V (f : A →+ B) (i : ℕ) (u : Grid n A) :
    odd f (n+1) (V i u) = -V i (odd f n u) := by
  apply each_eq ((odd f _).comp (V i)) (-((V i).comp (odd f _)))
  intro c _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.neg_apply,AddMonoidHom.comp_apply,V_one,
    odd_single,odd_single,sign_natural,V_one,dim_edge,sign_succ]

lemma plain_chain (d : A →+ A) (e : B →+ B) (f : A →+ B)
    (a : ∀ x, e (f x) = f (d x)) (u : Grid n A) :
    diff e n (plain f n u) = plain f n (diff d n u) := by
  induction u using Cube.induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | base z => rw [plain_single,diff_one,diff_one,plain_single,a]
  | point i v ih => rw [plain_H,diff_H,diff_H,plain_H,ih]
  | edge i v ih => rw [plain_V,diff_V,diff_V,map_sub,map_sub,plain_H,plain_H,plain_V,ih]

lemma odd_homotopy (d : A →+ A) (e : B →+ B) (f g k : A →+ B)
    (a : ∀ x, e (k x) + k (d x) = f x - g x) (u : Grid n A) :
    diff e n (odd k n u) + odd k n (diff d n u) = plain f n u - plain g n u := by
  induction u using Cube.induction with
  | zero => simp
  | add _ _ h k =>
    simp only [map_add];rw [add_add_add_comm,h,k];abel
  | base z =>
    rw [odd_single,dim_unit,diff_one,odd_single,dim_unit,plain_single,plain_single]
    change diff e 0 (single .unit _) + single .unit _ = _
    rw [diff_one,← single_add,a,single_sub]
  | point i v ih =>
    rw [odd_H,diff_H,diff_H,odd_H,plain_H,plain_H,← map_add,ih,map_sub]
  | edge i v ih =>
    rw [odd_V,map_neg,diff_V,diff_V,map_sub,map_sub,odd_H,odd_H,odd_V,plain_V,plain_V]
    rw [show diff e _ (odd k _ v)=_ from eq_sub_of_add_eq ih,map_sub,map_sub];abel

def append (o : Bool) (f : A →+ Grid 1 B) : (n : ℕ) → Grid n A →+ Grid (n+1) B
  | 0 => liftAddHom fun _ => f
  | n+1 => split (fun i => (H i).comp (append o f n))
    (fun i => if o then -((V i).comp (append o f n)) else (V i).comp (append o f n))

lemma append_base (o : Bool) (f : A →+ Grid 1 B) (x : A) :
    append o f 0 (single .unit x) = f x := by rw [append,liftAddHom_apply_single]

lemma append_H (o : Bool) (f : A →+ Grid 1 B) (i : ℕ) (u : Grid n A) :
    append o f (n+1) (H i u) = H i (append o f n u) := by rw [append,split_H];rfl

lemma append_V (f : A →+ Grid 1 B) (i : ℕ) (u : Grid n A) :
    append false f (n+1) (V i u) = V i (append false f n u) := by rw [append,split_V];rfl

lemma append_V_neg (f : A →+ Grid 1 B) (i : ℕ) (u : Grid n A) :
    append true f (n+1) (V i u) = -V i (append true f n u) := by rw [append,split_V];rfl

lemma append_chain (d : A →+ A) (e : B →+ B) (f : A →+ Grid 1 B)
    (a : ∀ x, diff e 1 (f x) = f (d x)) (u : Grid n A) :
    diff e (n+1) (append false f n u) = append false f n (diff d n u) := by
  induction u using Cube.induction with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | base z => rw [append_base,diff_one,append_base,a]
  | point i v ih => rw [append_H,diff_H,diff_H,append_H,ih]
  | edge i v ih => rw [append_V,diff_V,diff_V,map_sub,map_sub,append_H,append_H,append_V,ih]

lemma append_homotopy (d : A →+ A) (e : B →+ B) (f g k : A →+ Grid 1 B)
    (a : ∀ x, diff e 1 (k x) + k (d x) = f x - g x) (u : Grid n A) :
    diff e (n+1) (append true k n u) + append true k n (diff d n u) =
      append false f n u - append false g n u := by
  induction u using Cube.induction with
  | zero => simp
  | add _ _ h k =>
    simp only [map_add];rw [add_add_add_comm,h,k];abel
  | base z => rw [append_base,diff_one,append_base,append_base,append_base,a]
  | point i v ih =>
    rw [append_H,diff_H,diff_H,append_H,append_H,append_H,← map_add,ih,map_sub]
  | edge i v ih =>
    rw [append_V_neg,map_neg,diff_V,diff_V,map_sub,map_sub,append_H,append_H,append_V_neg,
      append_V,append_V]
    rw [show diff e _ (append true k _ v)=_ from eq_sub_of_add_eq ih,map_sub,map_sub];abel

end FiniteOrderTools.Paths.Cube
