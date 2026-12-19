import PathsEventsAction

/-! Directedness, support and degree of the universal columns. -/

noncomputable section
namespace HaefligerThurston.Paths.Events
open Wall Refinement Refinement.Tuples Assembly.Prism
open Finsupp (single singleAddHom)
open scoped Classical

variable {I K A : Type} [Ring A] {D : DGA A} {L : Shape D}
  (E : Alphabet L K) (keep : I → Prop) {q u : Index I K}

lemma column_formula (q : Index I K) :
    column E keep q =
      position q.2 (1:A) (Cube.ordinary Pos.Address (word q.1)) +
      sign _ (q.1.length+1)
        (install q.1 (E.boundary (regular L) keep (single q.2 1))) := by
  rw [Alphabet.boundary,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,post_single,
    show (regular L).d 1 = 0 from D.d_one,Finsupp.single_zero,map_zero,add_zero]
  rfl

lemma ordinary_words (l : List Pos.Address) :
    Cube.ordinary Pos.Address (word l) ∈ words (fun k => Face l k ∧ k ≠ []) := by
  rcases l with _|⟨x,_|⟨y,xs⟩⟩
  · rw [Cube.ordinary_empty];exact AddSubgroup.zero_mem _
  · rw [Cube.ordinary_point];exact AddSubgroup.zero_mem _
  rw [Cube.ordinary_higher]
  refine included (fun t u => ⟨u,?_⟩) (faces_words _)
  have h := u.length
  rw [List.length_cons,List.length_cons] at h
  exact List.ne_nil_of_length_pos (by omega)

def reaches (q u : Index I K) : Prop :=
  live keep u ∧ u.1.Sublist q.1 ∧ (vertices u.2).Sublist (vertices q.2)

lemma column_reaches (h : live keep q) : column E keep q ∈ held A (reaches keep q) := by
  rw [column_formula]
  apply AddSubgroup.add_mem
  · apply map_words _ (ordinary_words _)
    rintro l ⟨e,n⟩
    rw [position_one]
    exact held_single (i:=(l,q.2)) (P:=reaches keep q)
      ⟨⟨n,h.2⟩,sublist e,List.Sublist.refl _⟩ _
  apply sign_mem
  apply each_mem
  intro p hp
  rw [install_one]
  obtain ⟨u,a⟩ := E.boundary_inside (regular L) h.2.2 _ p hp
  exact held_single (i:=(q.1,p)) (P:=reaches keep q)
    ⟨⟨h.1,h.2.1.sublist u,a⟩,List.Sublist.refl _,u⟩ _

lemma row_reaches (e : u ∈ (row E keep q).support) : live keep q ∧ reaches keep q u := by
  by_cases h : live keep q
  · rw [row_eq E keep h] at e
    exact ⟨h,column_reaches E keep h u e⟩
  rw [row,ite_eq_right h,Finsupp.support_zero] at e
  exact False.elim (Finset.notMem_empty _ e)

lemma bar_grade (p : Key I K) :
    single p (1:A) ∈ (regular L).totalGrade E.wt (E.wt p) :=
  (regular L).single_grade (k:=0) rfl L.unit

lemma bar_bottom {p : Key I K} (h : E.wt p=0) :
    E.boundary (regular L) keep (single p 1) = 0 :=
  E.boundary_bottom _ _ (by rw [← h];exact bar_grade E p)

lemma column_grade (q : Index I K) :
    column E keep q ∈ graded L (height E) (height E q - 1) := by
  rw [column_formula]
  apply AddSubgroup.add_mem
  · apply map_words _ (ordinary_words _)
    rintro l ⟨e,n⟩
    rw [position_one]
    have a := e.length
    have t := List.length_pos_iff.mpr n
    apply single_degree _ _ _ L.unit
    change l.length-1+E.wt q.2+0=q.1.length-1+E.wt q.2-1
    omega
  apply sign_mem
  by_cases h : E.wt q.2=0
  · rw [bar_bottom E keep h,map_zero];exact AddSubgroup.zero_mem _
  apply each_mem
  intro p hp
  rw [install_one]
  obtain ⟨a,b⟩ := (regular L).entry (E.boundary_grade _ keep (bar_grade E q.2)) p hp
  apply single_degree _ _ _ (show _ ∈ L.grade _ from b)
  change q.1.length-1+E.wt p+(E.wt q.2-1-E.wt p) = q.1.length-1+E.wt q.2-1
  omega

lemma weights : Weights L (height E) (row E keep) := by
  intro q
  rw [row]
  split
  · exact column_grade _ _ _
  exact AddSubgroup.zero_mem _

lemma bottom {q : Index I K} (e : height E q=0) : row E keep q=0 := by
  by_cases h : live keep q
  · rw [row_eq E keep h,column_formula]
    unfold height at e
    have b : E.wt q.2=0 := by omega
    have a := List.length_pos_iff.mpr h.1
    obtain ⟨x,l⟩ := List.length_eq_one_iff.mp (show q.1.length=1 by omega)
    rw [bar_bottom E keep b,l,Cube.ordinary_point,map_zero,map_zero,map_zero,add_zero]
  exact ite_eq_right h

lemma decreases : Decreases (height E) (row E keep) := by
  intro q
  by_cases h : height E q=0
  · rw [bottom E keep h];exact AddSubgroup.zero_mem _
  have e := depth (weights E keep q)
  rwa [Nat.sub_add_cancel (by omega : 1≤height E q)] at e

end HaefligerThurston.Paths.Events
