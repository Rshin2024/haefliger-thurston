import TransportCore.WallSlotMerge

/-! A controlled based right resolution for one coordinate. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

open Finsupp FiniteOrderTools.Refinement
namespace Cluster
variable {Q : Menu P} {C : Cluster G} {v : Bar (Label G) (Normal G)} {m : ℕ}

lemma diff_head {l : List (Label G)} {i : Label G}
    (u : C.point Q k (simplex i.val)) (w : C.listOK Q k l) :
    Terms (C.loose Q (k+1)) (P.w k)
      ((basis G).put ((ringData G).d ((basis G).gen i)) (single l 1)) := by
  change Terms _ _ ((basis G).put ((ringData G).d ((ringData G).center (simplex i.val))) _)
  rw [DGA.d_center]
  exact put_terms (C.point_d Q u)
    ⟨l,1,list_raise (Nat.le_succ _) w,C.point_unit Q _,rfl⟩

lemma diff_simple {l : List (Label G)} (h : C.listOK Q k l) :
    Terms (C.loose Q (k+1)) (P.w (k+2+l.length*2)) ((basis G).diff (single l 1)) := by
  induction l with
  | nil =>
    change Terms _ _ ((basis G).diff (Basis.base _ _))
    rw [Basis.diff_base];exact Terms.empty
  | cons i l ih =>
    obtain ⟨u,w⟩ := list_cons.mp h
    rw [Grading.as_slot (basis G),Basis.diff_slot,List.length_cons,
      show k+2+(l.length+1)*2=k+2+l.length*2+1+1 by omega]
    have v := (diff_head u w).neg.enlarge (P.mono (show k ≤ k+2+l.length*2 by omega))
    have r := twist_prefix (C.point_weaken Q (Nat.le_succ _) u) (ih w)
    have y := (v.sub r).enlarge (P.plus _)
    have z := (front_terms u w).enlarge (P.mono (show k+2 ≤ k+2+l.length*2+1 by omega))
    exact (y.sub z).enlarge (P.plus _)

lemma slots_size (l : List (Label G)) : l.length ≤ (grading G).height l := by
  induction l with
  | nil => exact le_refl _
  | cons i l ih => rw [List.length_cons,Grading.height_cons];omega

theorem bar_rows (C : Cluster G) (Q : Menu P) (p : ℕ) :
    (C.pool Q).rows (C.slots Q p) (bar G).row (2+p*2) := by
  intro k l a
  have v := a.1
  have d := (slots_size l).trans v
  have t := restrict (diff_simple a.2) ((grading G).row_gr l)
    ((Nat.sub_le _ _).trans v)
  exact (Terms.relax t (fun _ => Pool.cell_raise (show k+1 ≤ k+(2+p*2) by omega))).enlarge
    (P.mono (by omega))

end Cluster
end FiniteOrderTools.Wall.Tuples
