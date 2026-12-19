import PathsMotionFaces

/-! Every differential occurrence has its own directed actor
and marked-pair certificates, with the standard total degree. -/

noncomputable section
namespace HaefligerThurston.Paths.Guide
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {I J K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N F r d n b : ℕ} {p : Key J K} {z : M}
  {T : Motion E I N F} (G : Guide T W) (π : J → I) (keep : J → Prop)

lemma source_face (u : r<N) (a : T.flies π p) (e : G.mark (r+1) (π p.1) d z)
    (h : E.wt p+d=r+1) :
    Terms (T.stamp π (G.face r) E.wt r) F (E.first W J (single p z)) := by
  obtain ⟨i,_|⟨⟨k,j⟩,xs⟩⟩ := p
  · change Terms _ _ (E.first W J (root K i z))
    rw [E.first_root];exact Terms.empty
  let q : Key J K := (j,xs)
  change E.wt (step i k q)+d=r+1 at h
  rw [E.wt_step] at h
  obtain ⟨y,g⟩ := (T.step_iff π i k q).mp a
  change Terms _ _ (E.first W J (single (step i k q) z))
  rw [← E.prepend_single,E.first_prepend,post_single]
  apply (G.act u.le (by omega) y e).change (singleAddHom q)
  exact fun x t => ⟨q,x,_,g,t,by omega,rfl⟩

lemma coefficient_face (u : r<N) (a : T.flies π p) (e : G.mark (r+1) (π p.1) d z)
    (h : E.wt p+d=r+1) :
    Terms (T.stamp π (G.face r) E.wt r) F
      (E.parity J M (post J K W.d (single p z))) := by
  rw [post_single,E.parity_single]
  apply Terms.signed
  cases d with
  | zero =>
    rw [W.bottom (G.grade (by omega) (by omega) e),Finsupp.single_zero];exact Terms.empty
  | succ d =>
    apply (G.down u (by omega) e).change (singleAddHom p)
    exact fun y t => ⟨p,y,d,a,t,by omega,rfl⟩

lemma other_faces (u : r<N) (a : T.flies π p) (e : G.mark (r+1) (π p.1) d z)
    (h : E.wt p+d=r+1) :
    Terms (T.stamp π (G.face r) E.wt r) (p.2.length*(F+F)) (E.rest keep (single p z)) := by
  by_cases w : E.wt p = 0
  · have b := E.length_le_wt p
    have c := List.length_eq_zero_iff.mp (show p.2.length=0 by omega)
    obtain ⟨i,l⟩ := p
    change l = [] at c
    subst l
    change Terms _ _ (E.rest keep (root K i z))
    rw [E.rest_root];exact Terms.empty
  have g := T.rest_price π keep a (by omega) z
  have f := T.stamp_of_packet π (G.idle u (by omega) e) g
  rwa [show E.wt p-1+d=r by omega] at f

lemma boundary_one (u : r<N) (a : T.flies π p) (e : G.mark (r+1) (π p.1) d z)
    (h : E.wt p+d=r+1) :
    Terms (T.stamp π (G.face r) E.wt r) ((2*N+2)*F) (E.boundary W keep (single p z)) := by
  rw [Alphabet.boundary,AddMonoidHom.add_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply]
  refine ((G.source_face π u a e h).add (G.other_faces π keep u a e h) |>.add
      (G.coefficient_face π u a e h)).enlarge ?_
  have b := Nat.mul_le_mul_right (F+F) ((E.length_le_wt p).trans (show E.wt p≤N by omega))
  nlinarith

end HaefligerThurston.Paths.Guide
