import PathsScaleActor

/-!
# Classification at horizontal heights zero and one

Every edge is an ordered position pair or one degree-zero arrow.
A visible starting site gives both signed ends. An invisible starting
site gives just the permitted target.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical Diagram

namespace Plots
open Diagram
variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

lemma point_aug (k : Label π) (h : (alphabet π).degree k=0) :
    (ring π).e ((alphabet π).atom k)=1 := by
  obtain ⟨X,F,l,r,e⟩ := letter_basic k
  change eps G (Diagram.P π ((alphabet π).atom k))=1
  rw [e,vertex_draw,eps_map]
  rw [h] at r
  obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp r
  exact eps_point _

end Plots

namespace Events
variable {I K A : Type} [Ring A] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {keep : I → Prop} {q : Index I K}
  {x y : Pos.Address} {i j : I} {k l : K}

def point (x : Pos.Address) (i : I) : Index I K := ([x],i,[])

lemma zero_shape (h : live keep q) (a : height E q=0) :
    ∃ x i, q=point x i ∧ keep i := by
  have b := List.length_pos_iff.mpr h.1
  have c := E.length_le_wt q.2
  unfold height at a
  obtain ⟨x,v⟩ := List.length_eq_one_iff.mp (show q.1.length=1 by omega)
  have e : q.2.2=[] := List.length_eq_zero_iff.mp (by omega)
  refine ⟨x,q.2.1,Prod.ext v (Prod.ext rfl e),?_⟩
  have k := h.2.2
  rw [last,e] at k
  exact k

lemma one_shape (h : live keep q) (a : height E q=1) :
    (∃ x y i, q=([x,y],i,[]) ∧ keep i) ∨
    (∃ x i j k, q=([x],i,[(k,j)]) ∧ keep j ∧ E.degree k=0) := by
  have b := List.length_pos_iff.mpr h.1
  have c := E.length_le_wt q.2
  unfold height at a
  have k := h.2.2
  by_cases e : q.2.2=[]
  · left
    rw [last,e] at k
    rw [Alphabet.wt,e,List.map_nil,List.sum_nil] at a
    obtain ⟨x,y,v⟩ := List.length_eq_two.mp (show q.1.length=2 by omega)
    exact ⟨x,y,q.2.1,Prod.ext v (Prod.ext rfl e),k⟩
  right
  have r := List.length_pos_iff.mpr e
  obtain ⟨x,v⟩ := List.length_eq_one_iff.mp (show q.1.length=1 by omega)
  obtain ⟨⟨u,j⟩,p⟩ := List.length_eq_one_iff.mp (show q.2.2.length=1 by omega)
  rw [last,p] at k
  refine ⟨x,q.2.1,j,u,Prod.ext v (Prod.ext rfl p),k,?_⟩
  simp only [Alphabet.wt,p,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at a
  omega

lemma position_column (h : live keep ([x,y],i,([] : List (K×I)))) :
    (matrix E keep).row ([x,y],i,[]) =
      single (point y i) (1:A) - single (point x i) 1 := by
  change row _ _ _ = _
  rw [row_eq E keep h,column_formula]
  simp only [Cube.ordinary_higher,faces_cons,faces_nil,map_zero,sub_zero,prepend_word,
    map_sub,position_one,bar_bottom E keep (p:=(i,[])) rfl,add_zero]
  rfl

lemma path_term (d : E.degree k=0) (v : D.e (E.atom k)=1) (keep : I → Prop) (i j : I) :
    paths E (regular L) keep ([x],i,[(k,j)]) 1 =
      single (j,[]) (E.atom k) - if keep i then single (i,[]) (1:A) else 0 := by
  change E.first _ _ (single (i,[(k,j)]) 1) + E.rest keep (single (i,[(k,j)]) 1) = _
  have a := E.graded k
  rw [d] at a
  rw [←E.prepend_root,E.first_prepend,E.rest_prepend,post_root,E.fuse_root,E.rest_root,
    L.bottom a,v,one_smul,map_zero,AddMonoidHom.zero_apply,map_zero,sub_zero,sub_zero,gate]
  change root K j (E.atom k*1) + _ = _
  rw [mul_one,sub_eq_add_neg]
  split <;> rfl

lemma arrow_column (h : live keep ([x],i,[(k,j)]))
    (d : E.degree k=0) (v : D.e (E.atom k)=1) :
    (matrix E keep).row ([x],i,[(k,j)]) =
      single (point x j) (E.atom k) - if keep i then single (point x i) 1 else 0 := by
  change row _ _ _ = _
  rw [row_eq E keep h,column,horizontal]
  simp only [Cube.ordinary_point,map_zero,zero_add,List.length_cons,List.length_nil,
    sign_succ,Refinement.sign_zero,neg_neg]
  rw [path_term d v,map_sub,install_one]
  split
  · rw [install_one];rfl
  rw [map_zero];rfl

lemma position_labels (h : live keep ([x,y],i,([] : List (K×I)))) (e : E.atom l=1) :
    labels E keep ([x,y],i,[]) =
      single (point y i,l) 1 - single (point x i,l) 1 := by
  rw [labels,position_column h,map_sub,records_one,records_one,←e,E.index,introduce_one,
    introduce_one]

lemma arrow_labels (h : live keep ([x],i,[(k,j)]))
    (d : E.degree k=0) (v : D.e (E.atom k)=1) (e : E.atom l=1) :
    labels E keep ([x],i,[(k,j)]) =
      single (point x j,k) 1 - if keep i then single (point x i,l) 1 else 0 := by
  rw [labels,arrow_column h d v,map_sub,records_one,E.index,introduce_one]
  split
  · rw [records_one,←e,E.index,introduce_one]
  rw [map_zero]

end Events
end HaefligerThurston.Paths
