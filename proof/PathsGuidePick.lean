import PathsMotionSelect

/-! Acting by the omitted prefix on the marked source coefficient. -/

noncomputable section
namespace HaefligerThurston.Paths.Guide
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {I J K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N F r d n b : ℕ} {p : Key I K}
  {T : Motion E I N F} (G : Guide T W) (π : J → I) (keep : J → Prop)

lemma first_one {q : Key J K} {z : M} (u : r≤N) (e : T.flies π q)
    (w : G.mark (r+1) (π q.1) d z) (l : E.mass q+d≤N) :
    Terms (T.stamp π (G.face r) E.mass (E.mass q+d)) F (E.first W J (single q z)) := by
  obtain ⟨i,_|⟨⟨k,j⟩,xs⟩⟩ := q
  · change Terms _ _ (E.first W J (root K i z))
    rw [E.first_root];exact Terms.empty
  let p : Key J K := (j,xs)
  change E.mass (step i k p)+d≤N at l
  rw [E.mass_step] at l
  obtain ⟨h,g⟩ := (T.step_iff π i k p).mp e
  change Terms (T.stamp π _ E.mass (E.mass (step i k p)+d)) F
    (E.first W J (single (step i k p) z))
  rw [← E.prepend_single,E.first_prepend,post_single,E.mass_step]
  apply (G.act u (by omega) h w).change (singleAddHom p)
  exact fun a ha => ⟨p,a,_,g,ha,by omega,rfl⟩

lemma pick_price {j : J} {ys : List J} {z : M}
    (a : π j=p.1) (e : T.flies id p) (w : G.mark (N+1) p.1 d z)
    (l : E.mass p+d≤N) :
    Terms (T.stamp π (G.face N) E.mass (E.mass p+d)) (F^(p.2.length+ys.length+1))
      (E.pick W π keep ys (single p z)) := by
  rw [E.pick_eq W π keep j,pow_succ]
  apply (T.identity_route π keep ys z a e (by omega)).map
  rintro _ ⟨q,h,g,r,rfl⟩
  have y : G.mark (N+1) (π q.1) d z := by rw [h,a];exact w
  rw [←r]
  exact G.first_one _ le_rfl g y (by omega)

lemma pick_total {h : I → ℕ} {j : J} {ys : List J} {z : M}
    (s : Strict h (vertices p)) (a : Align h π (vertices p) ys)
    (r : ys.length=(vertices p).length) (u : π j=p.1)
    (e : T.flies id p) (w : G.mark (N+1) p.1 d z) (l : E.wt p+d ≤ N) :
    Terms (T.stamp π (G.mark N) E.wt (E.wt p+d)) (F^(p.2.length*2+2))
      (E.pick W π keep ys (single p z)) := by
  have h' := Price.weight p l
  have b := G.pick_price π keep (ys:=ys) u e w h'
  have eq : p.2.length+ys.length+1=p.2.length*2+2 := by
    rw [r,vertices,List.length_cons,List.length_map];omega
  rw [eq] at b
  apply on_support b
  rintro _ ⟨q,x,k,g,y,t,rfl⟩
  refine ⟨_,_,rfl,fun hq => ⟨q,x,k,g,G.weaken le_rfl (by omega) y,?_,rfl⟩⟩
  have v := E.pick_line W keep s a z q hq
  rw [← v] at r
  simp only [vertices,List.length_cons,List.length_map] at r
  rw [E.wt_mass,E.wt_mass];omega

end HaefligerThurston.Paths.Guide
