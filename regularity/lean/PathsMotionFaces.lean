import PathsGuidePick

/-! Internal arrow derivatives and nonsource faces preserve the
directed actor witnesses and the exact source coefficient. -/

noncomputable section
namespace HaefligerThurston.Paths.Motion
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {I J K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N F r d n b : ℕ} {p : Key J K}
  (T : Motion E I N F) (π : J → I) (keep : J → Prop)

lemma stop_total (j : J) (k : K) (z : M) :
    Terms (T.packet π z j E.wt (E.degree k+0)) F (D.e (E.atom k) • gate K keep j z) := by
  cases h : E.degree k with
  | zero =>
    rcases T.aug k with e|e
    · rw [e,zero_smul];exact Terms.empty
    rw [e,one_smul,gate]
    split
    · exact (Terms.single (T.root_packet π z j E.wt)).enlarge T.positive
    rw [AddMonoidHom.zero_apply];exact Terms.empty
  | succ r =>
    have g := E.graded k
    rw [h] at g
    rw [L.positive g,zero_smul];exact Terms.empty

lemma fuse_price {i : J} {k : K} (a : T.edge (π i) (π p.1) k) (e : T.flies π p)
    (w : E.degree k+E.wt p≤N) (z : M) :
    Terms (T.packet π z i E.wt (E.degree k+E.wt p)) F
      (E.fuse keep i (E.atom k) (single p z)) := by
  obtain ⟨j,_|⟨⟨u,r⟩,xs⟩⟩ := p
  · change Terms (T.packet _ _ _ _ (E.degree k+0)) _ (E.fuse keep i _ (root K j z))
    rw [E.fuse_root];exact T.stop_total π keep i k z
  let q : Key J K := (r,xs)
  change E.degree k+E.wt (step j u q) ≤ N at w
  rw [E.wt_step] at w
  obtain ⟨j',t⟩ := (T.step_iff π j u q).mp e
  change T.edge (π i) (π j) k at a
  change Terms (T.packet π z i E.wt (E.degree k+E.wt (step j u q))) F
    (E.fuse keep i _ (single (step j u q) z))
  rw [← E.prepend_single,E.fuse_prepend,E.wt_step]
  refine (T.mul a j' (by omega)).change ((E.prepend i).flip (single q z)) ?_
  rintro _ ⟨v,g,h,rfl⟩
  change T.packet _ _ _ _ _ (E.prepend i (E.atom v) (single q z))
  rw [E.prepend_single]
  exact ⟨_,rfl,(T.step_iff ..).mpr ⟨g,t⟩,by rw [E.wt_step];omega,rfl⟩

lemma arrow_price {i : J} {k : K} (a : T.edge (π i) (π p.1) k) (e : T.flies π p)
    (w : E.degree k≤N) (z : M) :
    Terms (T.packet π z i E.wt (E.degree k+E.wt p)) F
      (E.prepend i (D.d (E.atom k)) (E.parity J M (single p z))) := by
  by_cases h : E.degree k = 0
  · have t := E.graded k
    rw [h] at t
    rw [L.bottom t,map_zero,AddMonoidHom.zero_apply];exact Terms.empty
  rw [E.parity_single,sign_natural]
  apply Terms.signed
  refine (T.arrow a w).change ((E.prepend i).flip (single p z)) ?_
  rintro _ ⟨u,g,t,rfl⟩
  change T.packet _ _ _ _ _ (E.prepend i (E.atom u) (single p z))
  rw [E.prepend_single]
  exact ⟨_,rfl,(T.step_iff ..).mpr ⟨g,e⟩,by rw [E.wt_step];omega,rfl⟩

lemma rest_price (e : T.flies π p) (l : E.wt p ≤ N) (z : M) :
    Terms (T.packet π z p.1 E.wt (E.wt p-1)) (p.2.length*(F+F))
      (E.rest keep (single p z)) := by
  obtain ⟨i,xs⟩ := p
  induction xs generalizing i with
  | nil =>
    change Terms _ _ (E.rest keep (root K i z))
    rw [E.rest_root];exact Terms.empty
  | cons u xs ih =>
    obtain ⟨k,j⟩ := u
    let q : Key J K := (j,xs)
    change E.wt (step i k q) ≤ N at l
    rw [E.wt_step] at l
    obtain ⟨a,g⟩ := (T.step_iff π i k q).mp e
    change Terms (T.packet π z i E.wt (E.wt (step i k q)-1)) ((q.2.length+1)*(F+F))
      (E.rest keep (single (step i k q) z))
    rw [← E.prepend_single,E.rest_prepend,E.wt_step,add_mul,one_mul,add_comm _ (F+F),
      show E.degree k+1+E.wt q-1=E.degree k+E.wt q by omega]
    refine ((T.fuse_price π keep a g (by omega) z).neg.sub
      (T.arrow_price π a g (by omega) z)).sub ?_
    by_cases h : E.wt q = 0
    · have b : xs.length ≤ E.wt q := E.length_le_wt q
      have v := List.length_eq_zero_iff.mp (show xs.length=0 by omega)
      subst xs
      change Terms _ _ (E.prepend i _ (E.rest keep (root K j z)))
      rw [E.rest_root,map_zero];exact Terms.empty
    rw [show E.degree k+E.wt q=E.degree k+1+(E.wt q-1) by omega]
    exact T.packet_wt π a (ih j g (by change E.wt q≤N;omega))

end HaefligerThurston.Paths.Motion
