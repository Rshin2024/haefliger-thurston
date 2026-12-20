import TransportCore.WallLabels

/-! The bar contraction preserves every admissible slot and has
per-input width one, even before combining repeated terms. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

open Finsupp FiniteOrderTools.Refinement
namespace Cluster
variable {Q : Menu P} {C : Cluster G} {v : Bar (Label G) (Normal G)} {m : ℕ}


lemma put_point {a : Normal G} (x : C.point Q k a) (u : Terms (C.loose Q k) m v) :
    Terms (C.loose Q k) m ((basis G).put a v) := by
  obtain ⟨S,n,g,t,l,e,b,rfl⟩ := x
  by_cases h : Active l
  · let i : Label G := ⟨l,h⟩
    rw [←(basis G).put_center]
    change Terms _ _ ((basis G).put ((basis G).gen i) v)
    rw [Basis.put_gen]
    exact loose_prefix (i:=i) ⟨S,n,g,t,l,e,b,rfl⟩ u
  · have z : (basis G).coeff (simplex l) = 0 := by
      change coords G (simplex l) = 0
      rw [coords_simplex,select,dite_eq_right h]
    rw [Basis.put,AddMonoidHom.comp_apply,z,map_zero,AddMonoidHom.zero_apply]
    exact Terms.empty

lemma put_terms {a : Normal G} (x : Terms (C.point Q k) m a) (u : C.loose Q k v) :
    Terms (C.loose Q k) m ((basis G).put a v) := by
  have d := x.map ((AddMonoidHom.eval v).comp (basis G).put)
    (fun _ p => put_point p (Terms.single u))
  rw [mul_one] at d
  exact d

lemma twist_prefix {i : Label G} (h : C.point Q k (simplex i.val))
    (u : Terms (C.loose Q k) m v) :
    Terms (C.loose Q k) m ((basis G).put ((ringData G).s ((basis G).gen i)) v) := by
  rw [(shape G).parity ((grading G).gen i),Grading.put_signed,Basis.put_gen]
  exact (loose_prefix h u).signed _

lemma append_simple {l : List (Label G)} {a : Normal G} (u : C.listOK Q k l)
    (x : C.point Q k a) :
    Terms (C.loose Q k) 1 ((basis G).append (single l a)) := by
  induction l with
  | nil =>
    change Terms _ _ ((basis G).append (empty _ a))
    rw [Basis.append_empty]
    exact (put_point x (Terms.single ⟨[],_,by simp [listOK],C.point_unit Q k,rfl⟩)).neg
  | cons i l ih =>
    rw [Grading.as_slot (basis G),Basis.append_gen]
    exact (twist_prefix (list_cons.mp u).1 (ih (list_cons.mp u).2)).neg

lemma append_cost (u : Terms (C.loose Q k) m v) :
    Terms (C.loose Q k) m ((basis G).append v) := by
  rw [←mul_one m]
  apply u.map
  rintro _ ⟨_,_,w,x,rfl⟩
  exact append_simple w x

theorem bar_fast (C : Cluster G) (Q : Menu P) (p : ℕ) :
    (C.pool Q).fast (C.slots Q p) (bar G) (barFill G) 0 := by
  intro n l k z g u
  have d : Terms (C.loose Q k) (P.w k) z := by
    apply Terms.relax u
    rintro _ ⟨a,x,y,v,rfl⟩
    exact ⟨a,x,y.2,v,rfl⟩
  exact restrict (append_cost d) ((grading G).append_gr g) l

end Cluster
end FiniteOrderTools.Wall.Tuples
