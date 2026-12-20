import PathsEventsParts

/-!
# Uniformly many directed events at each horizontal label

Each surviving entry of the positioned differential has an actual
actor certificate. Each surviving output label retains every test on
its arrow word, and remains on a sublist of the original position
tuple and of the original lifted geometric flag.
-/

noncomputable section
namespace HaefligerThurston.Paths.Events
open Wall Refinement Refinement.Tuples Assembly.Prism
open Finsupp (single singleAddHom)
open scoped Classical

variable {I J K A : Type} [Ring A] {D : DGA A} {L : Shape D} {E : Alphabet L K}
  {N F b : ℕ} (T : Motion E I N F) (π : J → I) (keep : J → Prop)
  {q u : Index J K}

def emits (q : Index J K) (v : Finite J K A) :=
  ∃ u k, T.flies π u.2 ∧ T.edge (π q.2.1) (π u.2.1) k ∧ single u (E.atom k) = v

lemma unchanged {p : Key J K} (t : T.flies π p) (h : p.1 = q.2.1) (l : List Pos.Address) :
    emits T π q (single (l,p) 1) := by
  obtain ⟨k,m,_,r⟩ := T.ident (π p.1)
  exact ⟨(l,p),k,t,h ▸ m,by rw [r]⟩

lemma position_terms (g : T.flies π q.2) :
    Terms (emits T π q) q.1.length (position q.2 1 (Cube.ordinary Pos.Address (word q.1))) := by
  obtain ⟨_ | ⟨a,_|⟨b,l⟩⟩,p⟩ := q
  · change Terms _ _ (position _ _ (Cube.ordinary _ (word [])))
    rw [Cube.ordinary_empty,map_zero]; exact Terms.empty
  · change Terms _ _ (position _ _ (Cube.ordinary _ (word [a])))
    rw [Cube.ordinary_point,map_zero]; exact Terms.empty
  change Terms _ (a::b::l).length (position p _ (Cube.ordinary _ (word (a::b::l))))
  rw [Cube.ordinary_higher,← mul_one (a::b::l).length]
  apply from_lists (ListBound.boundary _)
  intro z _
  rw [position_one];exact Terms.single (unchanged T π g rfl _)

lemma first_terms (g : T.flies π q.2) :
    Terms (emits T π q) 1 (install q.1 (E.first (regular L) J (single q.2 1))) := by
  obtain ⟨l,i,_|⟨⟨k,j⟩,xs⟩⟩ := q
  · change Terms _ _ (install _ (E.first _ _ (root K i 1)))
    rw [E.first_root,map_zero];exact Terms.empty
  obtain ⟨w,h⟩ := (T.step_iff π i k (j,xs)).mp g
  change Terms _ _ (install l (E.first _ _ (single (step i k (j,xs)) 1)))
  rw [← E.prepend_single,E.first_prepend,post_single,install_one]
  exact Terms.single ⟨(l,j,xs),k,h,w,by
    change single _ (E.atom k) = single _ (E.atom k*1);rw [mul_one]⟩

lemma rest_terms (g : T.flies π q.2) (e : E.wt q.2≤N) :
    Terms (emits T π q) (q.2.2.length*(F+F)) (install q.1 (E.rest keep (single q.2 1))) := by
  apply (T.rest_price π keep g e (1:A)).change
  rintro _ ⟨p,h,t,_,rfl⟩
  rw [install_one];exact unchanged T π t h _

def fee (N F : ℕ) := N+2+N*(F+F)

theorem row_terms (g : T.flies π q.2) (e : height E q ≤ N) :
    Terms (emits T π q) (fee N F) ((matrix E keep).row q) := by
  change Terms _ _ (row E keep q)
  rw [row]
  split
  · have m := E.length_le_wt q.2
    rw [column,horizontal,paths,map_add]
    unfold height at e
    refine ((position_terms T π g).add
      (((first_terms T π g).add (rest_terms T π keep g (by omega))).signed _)).enlarge ?_
    have k := Nat.mul_le_mul_right (F+F) (show q.2.2.length ≤ N by omega)
    unfold fee;omega
  exact Terms.empty

lemma survives {v : Finite J K A} (w : Terms (emits T π q) b v) {k : K}
    (a : k ∈ (E.coord (v u)).support) : T.flies π u.2 ∧ T.edge (π q.2.1) (π u.2.1) k := by
  induction w with
  | zero => simp at a
  | single h =>
    obtain ⟨v,l,g,e,rfl⟩ := h
    by_cases t : u=v
    · subst v
      rw [Finsupp.single_eq_same,E.index] at a
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset a)]
      exact ⟨g,e⟩
    rw [Finsupp.single_eq_of_ne t,map_zero,Finsupp.support_zero] at a
    exact False.elim (Finset.notMem_empty _ a)
  | neg _ ih => rw [Finsupp.neg_apply,map_neg,Finsupp.support_neg] at a;exact ih a
  | add _ _ ih ik =>
    rw [Finsupp.add_apply,map_add] at a
    exact (Finset.mem_union.mp (Finsupp.support_add a)).elim ih ik
  | enlarge _ _ ih => exact ih a

lemma carries (g : T.flies π q.2) (e : height E q ≤ N) {k : K}
    (a : k ∈ (E.coord ((matrix E keep).row q u)).support) :
    reaches keep q u ∧ T.flies π u.2 ∧ T.edge (π q.2.1) (π u.2.1) k ∧
      height E u + E.degree k + 1 = height E q := by
  have h := E.active_mem a
  obtain ⟨v,p⟩ := survives T π (row_terms T π keep g e) a
  obtain ⟨t,x⟩ := degree_entry ((matrix E keep).homogeneous q) _ h
  have r := E.graded_index x a
  have s := low_iff.mp ((matrix E keep).small q) _ h
  exact ⟨(row_reaches _ _ h).2,v,p,by omega⟩

end HaefligerThurston.Paths.Events
