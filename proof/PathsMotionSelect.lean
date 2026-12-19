import PathsMotion

/-!
# Directed labels after an ordered selection

Before deleting the temporary source, the coefficient stays exactly
the same. Every emitted arrow has a witness between the two selected
owners, including the unit on repeated vertices.
-/

noncomputable section
namespace HaefligerThurston.Paths.Motion
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {I J K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N F r d n b : ℕ} {p : Key I K}
  (T : Motion E I N F) (π : J → I) (keep : J → Prop)

lemma stop_price (j : J) (k : K) (z : M) :
    Terms (T.packet π z j E.mass (E.degree k+0)) 1 (D.e (E.atom k) • gate K keep j z) := by
  cases h : E.degree k with
  | zero =>
    rcases T.aug k with e|e
    · rw [e,zero_smul];exact Terms.empty
    rw [e,one_smul,gate]
    split
    · exact Terms.single (T.root_packet π z j E.mass)
    rw [AddMonoidHom.zero_apply];exact Terms.empty
  | succ r =>
    have g := E.graded k
    rw [h] at g
    rw [L.positive g,zero_smul];exact Terms.empty

lemma route_price {j : J} (ys : List J) {k : K} (z : M)
    (a : T.edge (π j) p.1 k) (e : T.flies id p) (l : E.degree k+E.mass p≤N) :
    Terms (T.packet π z j E.mass (E.degree k+E.mass p)) (F^(p.2.length+ys.length))
      (E.via π keep j ys (E.atom k) (single p z)) := by
  generalize he : p.2.length+ys.length=m
  induction m using Nat.strong_induction_on generalizing p j ys k with
  | h m ih =>
    by_cases hit : ∃ y us, ys = y::us ∧ π y = p.1
    · obtain ⟨y,us,rfl,v⟩ := hit
      obtain ⟨t,h,r,w⟩ := T.ident p.1
      have ht : T.edge (π y) p.1 t := by rw [v];exact h
      have g := ih (p.2.length+us.length) (by rw [List.length_cons] at he;omega)
        us ht e (by omega) rfl
      rw [w,r,zero_add] at g
      rw [E.via_hit π keep v]
      have b : T.edge (π j) (π y) k := by rw [v];exact a
      exact (T.packet_mass π b g).enlarge (T.power (by rw [List.length_cons] at he;omega))
    obtain ⟨i,_|⟨⟨u,v⟩,xs⟩⟩ := p
    · change Terms (T.packet π z j E.mass (E.degree k+0)) _
        (E.via π keep j ys (E.atom k) (root K i z))
      have r : 1 ≤ F^m := Nat.one_le_pow _ _ T.positive
      cases ys with
      | nil => rw [E.via_nil_root];exact (T.stop_price π keep j k z).enlarge r
      | cons y ys =>
        have w : π y ≠ i := fun w => hit ⟨_,_,rfl,w⟩
        rw [E.via_miss_root π keep w];exact (T.stop_price π keep j k z).enlarge r
    let q : Key I K := (v,xs)
    change E.degree k+E.mass (step i u q) ≤ N at l
    rw [E.mass_step] at l
    change T.edge (π j) i k at a
    have b : T.edge i q.1 u ∧ T.flies id q := (T.step_iff id i u q).mp e
    change Terms (T.packet π z j E.mass (E.degree k+E.mass (step i u q))) (F^m)
      (E.via π keep j ys (E.atom k) (single (step i u q) z))
    have skip : E.via π keep j ys (E.atom k) (single (step i u q) z) =
        E.via π keep j ys (E.atom u * E.atom k) (single q z) := by
      rw [← E.prepend_single]
      cases ys with
      | nil => rw [E.via_nil_prepend]
      | cons y ys => exact E.via_miss_prepend π keep (fun w => hit ⟨_,_,rfl,w⟩) _ _ _ _ _
    change q.2.length+1+ys.length=m at he
    have t : F^m=F*F^(q.2.length+ys.length) := by
      rw [show m=q.2.length+ys.length+1 by omega,pow_succ']
    rw [skip,t]
    refine (T.mul a b.1 (by omega)).map
      ((E.via π keep j ys).flip (single q z)) ?_
    rintro _ ⟨l',g,r,rfl⟩
    rw [E.mass_step,show E.degree k+(E.degree u+E.mass q)=E.degree l'+E.mass q by omega]
    exact ih _ (by omega) _ g b.2 (by omega) rfl

lemma identity_route {j : J} (ys : List J) (z : M) (a : π j=p.1)
    (e : T.flies id p) (l : E.mass p≤N) :
    Terms (T.packet π z j E.mass (E.mass p)) (F^(p.2.length+ys.length))
      (E.via π keep j ys 1 (single p z)) := by
  obtain ⟨k,h,r,w⟩ := T.ident p.1
  have b : T.edge (π j) p.1 k := by rw [a];exact h
  have u := T.route_price π keep ys z b e (by omega)
  rwa [w,r,zero_add] at u

end HaefligerThurston.Paths.Motion
