import PathsSelectPrice

/-!
# Uniform cost of individual bar faces

For total degree at most N the cost of the entire bar differential
on one term is at most (2*N+2)*R, irrespective of the old matrix.
-/

noncomputable section
namespace HaefligerThurston.Paths.Price
open Wall Finsupp Refinement Refinement.Tuples
open scoped Classical

variable {I K M A : Type} [AddCommGroup M] [Ring A] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N R n d b : ℕ} {z : M}
  (P : Price E W N R) (keep : I → Prop)

lemma stop_total (i : I) (e : P.mark d z) (k : K) :
    Terms (P.Token E.wt (E.degree k+(0+d))) R (D.e (E.atom k) • gate K keep i z) := by
  cases h : E.degree k with
  | zero =>
    rcases P.aug k with r|r
    · rw [r,zero_smul];exact Terms.empty
    rw [r,one_smul,zero_add]
    exact (P.gate_width keep E.wt i e).enlarge P.pos
  | succ n =>
    have a := E.graded k
    rw [h] at a
    rw [L.positive a,zero_smul];exact Terms.empty

lemma fuse_price (i : I) (e : P.mark d z) (k : K) (p : Key I K) (l : E.degree k+E.wt p+d ≤ N) :
    Terms (P.Token E.wt (E.degree k+(E.wt p+d))) R
      (E.fuse keep i (E.atom k) (single p z)) := by
  obtain ⟨j,_|⟨⟨u,r⟩,xs⟩⟩ := p
  · change Terms (P.Token _ (E.degree k+(0+d))) _ (E.fuse keep i _ (root K j z))
    rw [E.fuse_root];exact P.stop_total keep i e k
  let q : Key I K := (r,xs)
  change E.degree k+E.wt (step j u q)+d ≤ N at l
  rw [E.wt_step] at l
  change Terms (P.Token _ (E.degree k+(E.wt (step j u q)+d))) R
    (E.fuse keep i _ (single (step j u q) z))
  rw [← E.prepend_single,E.fuse_prepend,E.wt_step]
  refine (P.mul u k (by omega)).change ((E.prepend i).flip (single q z)) ?_
  rintro _ ⟨v,h,rfl⟩
  change P.Token _ _ (E.prepend i (E.atom v) (single q z))
  rw [E.prepend_single]
  exact ⟨_,_,_,e,by rw [E.wt_step];omega,rfl⟩

lemma arrow_price (i : I) (e : P.mark d z) (k : K) (p : Key I K) (l : E.degree k ≤ N) :
    Terms (P.Token E.wt (E.degree k+(E.wt p+d))) R
      (E.prepend i (D.d (E.atom k)) (E.parity I M (single p z))) := by
  by_cases h : E.degree k = 0
  · have a := E.graded k
    rw [h] at a
    rw [L.bottom a,map_zero,AddMonoidHom.zero_apply];exact Terms.empty
  rw [E.parity_single,sign_natural]
  apply Terms.signed
  refine (P.arrow k l).change ((E.prepend i).flip (single p z)) ?_
  rintro _ ⟨u,a,rfl⟩
  change P.Token _ _ (E.prepend i (E.atom u) (single p z))
  rw [E.prepend_single]
  exact ⟨_,_,_,e,by rw [E.wt_step];omega,rfl⟩

lemma rest_price (e : P.mark d z) (p : Key I K) (l : E.wt p + d ≤ N) :
    Terms (P.Token E.wt (E.wt p+d-1)) (p.2.length*(R+R)) (E.rest keep (single p z)) := by
  obtain ⟨i,xs⟩ := p
  induction xs generalizing i with
  | nil =>
    change Terms _ _ (E.rest keep (root K i z))
    rw [E.rest_root];exact Terms.empty
  | cons u xs ih =>
    obtain ⟨k,j⟩ := u
    let q : Key I K := (j,xs)
    change E.wt (step i k q)+d ≤ N at l
    rw [E.wt_step] at l
    change Terms (P.Token _ (E.wt (step i k q)+d-1)) ((q.2.length+1)*(R+R))
      (E.rest keep (single (step i k q) z))
    rw [← E.prepend_single,E.rest_prepend,E.wt_step,add_mul,one_mul,add_comm _ (R+R),
      show E.degree k+1+E.wt q+d-1=E.degree k+(E.wt q+d) by omega]
    refine ((P.fuse_price keep i e k q (by omega)).neg.sub
      (P.arrow_price i e k q (by omega))).sub ?_
    by_cases h : E.wt q+d = 0
    · have a : xs.length ≤ E.wt q := E.length_le_wt q
      have v := List.length_eq_zero_iff.mp (show xs.length=0 by omega)
      subst xs
      change Terms _ _ (E.prepend i _ (E.rest keep (root K j z)))
      rw [E.rest_root,map_zero];exact Terms.empty
    rw [show E.degree k+(E.wt q+d)=E.degree k+1+(E.wt q+d-1) by omega]
    exact P.wt_head i k (ih j (by change E.wt q+d ≤ N;omega))

lemma first_total (e : P.mark d z) (p : Key I K) (l : E.wt p + d ≤ N) :
    Terms (P.Token E.wt (E.wt p+d-1)) R (E.first W I (single p z)) := by
  obtain ⟨i,_|⟨⟨k,j⟩,xs⟩⟩ := p
  · change Terms _ _ (E.first W I (root K i z))
    rw [E.first_root];exact Terms.empty
  let q : Key I K := (j,xs)
  change E.wt (step i k q)+d ≤ N at l
  rw [E.wt_step] at l
  change Terms (P.Token _ (E.wt (step i k q)+d-1)) R (E.first W I (single (step i k q) z))
  rw [← E.prepend_single,E.first_prepend,E.wt_step,
    show E.degree k+1+E.wt q+d-1=E.wt q+(E.degree k+d) by omega]
  exact P.post_width _ _ e k (by omega)

lemma vertical_price (e : P.mark d z) (p : Key I K) (l : E.wt p + d ≤ N) :
    Terms (P.Token E.wt (E.wt p+d-1)) R
      (E.parity I M (post I K W.d (single p z))) := by
  rw [post_single,E.parity_single]
  apply Terms.signed
  cases d with
  | zero =>
    rw [W.bottom (P.grade e),single_zero];exact Terms.empty
  | succ d =>
    refine (P.face (by omega) e).change (singleAddHom p) ?_
    intro m u
    exact ⟨_,_,_,u,by omega,rfl⟩

lemma boundary_price_one (e : P.mark d z) (p : Key I K) (l : E.wt p + d ≤ N) :
    Terms (P.Token E.wt (E.wt p+d-1)) ((2*N+2)*R) (E.boundary W keep (single p z)) := by
  rw [Alphabet.boundary,AddMonoidHom.add_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply]
  refine ((P.first_total e p l).add (P.rest_price keep e p l) |>.add
    (P.vertical_price e p l)).enlarge ?_
  have a := Nat.mul_le_mul_right (R+R) ((E.length_le_wt p).trans (show E.wt p ≤ N by omega))
  nlinarith

theorem boundary_price {u : Chain I K M} (e : Terms (P.Token E.wt n) b u) (l : n ≤ N) :
    Terms (P.Token E.wt (n-1)) (b*((2*N+2)*R)) (E.boundary W keep u) := by
  apply e.map
  rintro _ ⟨p,z,d,h,r,rfl⟩
  subst n
  exact P.boundary_price_one keep h p l

end HaefligerThurston.Paths.Price
