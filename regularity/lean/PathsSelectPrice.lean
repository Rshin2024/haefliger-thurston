import PathsPrice

/-! Cost of skipping and repeating vertices before the prism sum. -/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Finsupp Refinement Refinement.Tuples
open scoped Classical

variable {I J K M A : Type} [AddCommGroup M] [Ring A] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N R n d b : ℕ}

lemma on_support {T U : (I →₀ M) → Prop} {u : I →₀ M} (e : Terms T n u)
    (h : ∀ a, T a → ∃ i z, single i z = a ∧ (i ∈ u.support → U a)) : Terms U n u := by
  let f := filterAddHom (M:=M) (fun i => i ∈ u.support)
  have eq : f u = u := (filter_eq_self_iff ..).mpr fun _ e => mem_support_iff.mpr e
  have w : Terms U (n*1) (f u) := by
    apply e.map
    intro a ha
    obtain ⟨i,z,rfl,q⟩ := h a ha
    change Terms U _ (Finsupp.filter _ (single i z))
    by_cases t : i ∈ u.support
    · rw [filter_single_of_pos _ t];exact Terms.single (q t)
    rw [filter_single_of_neg _ t];exact Terms.empty
  rwa [eq,mul_one] at w

namespace Price
variable (P : Price E W N R) (π : J → I) (keep : J → Prop)

lemma stop_mass (j : J) {z : M} (e : P.mark d z) (k : K) :
    Terms (P.Token E.mass (E.degree k+(0+d))) 1 (D.e (E.atom k) • gate K keep j z) := by
  cases h : E.degree k with
  | zero =>
    rcases P.aug k with r|r
    · rw [r,zero_smul];exact Terms.empty
    rw [r,one_smul,zero_add]
    exact P.gate_width keep E.mass _ e
  | succ n =>
    have a := E.graded k
    rw [h] at a
    rw [L.positive a,zero_smul];exact Terms.empty

lemma via_price (j : J) (ys : List J) (k : K) (p : Key I K) {z : M} (e : P.mark d z)
    (l : E.degree k + (E.mass p + d) ≤ N) :
    Terms (P.Token E.mass (E.degree k + (E.mass p+d))) (R^(p.2.length+ys.length))
      (E.via π keep j ys (E.atom k) (single p z)) := by
  generalize he : p.2.length+ys.length = m
  induction m using Nat.strong_induction_on generalizing j ys k p with
  | h m ih =>
    by_cases hit : ∃ y us, ys = y::us ∧ π y = p.1
    · obtain ⟨y,us,rfl,v⟩ := hit
      obtain ⟨t,r,a⟩ := P.unit
      have b := ih (p.2.length+us.length) (by rw [List.length_cons] at he;omega)
        y us t p (by omega) rfl
      rw [a,r,zero_add] at b
      rw [E.via_hit π keep v]
      exact (P.mass_head _ _ b).enlarge (P.pow_mono (by rw [List.length_cons] at he;omega))
    obtain ⟨i,_|⟨⟨u,r⟩,xs⟩⟩ := p
    · change Terms (P.Token E.mass (E.degree k+(0+d))) (R^m)
        (E.via π keep j ys (E.atom k) (root K i z))
      have r : 1 ≤ R^m := Nat.one_le_pow _ _ P.pos
      cases ys with
      | nil => rw [E.via_nil_root];exact (P.stop_mass keep j e k).enlarge r
      | cons y ys =>
        have v : π y ≠ i := fun w => hit ⟨_,_,rfl,w⟩
        rw [E.via_miss_root π keep v];exact (P.stop_mass keep j e k).enlarge r
    let q : Key I K := (r,xs)
    change E.degree k + (E.mass (step i u q)+d) ≤ N at l
    rw [E.mass_step] at l
    change Terms (P.Token E.mass (E.degree k+(E.mass (step i u q)+d))) (R^m)
      (E.via π keep j ys (E.atom k) (single (step i u q) z))
    have skip : E.via π keep j ys (E.atom k) (single (step i u q) z) =
        E.via π keep j ys (E.atom u * E.atom k) (single q z) := by
      rw [← E.prepend_single]
      cases ys with
      | nil => rw [E.via_nil_prepend]
      | cons y ys => exact E.via_miss_prepend π keep (fun w => hit ⟨_,_,rfl,w⟩) _ _ _ _ _
    change q.2.length+1+ys.length=m at he
    have t : R^m = R * R^(q.2.length + ys.length) := by
      rw [show m=q.2.length+ys.length+1 by omega,pow_succ']
    rw [skip,t]
    refine (P.mul u k (by omega)).map
      ((E.via π keep j ys).flip (single q z)) ?_
    rintro _ ⟨v,r,rfl⟩
    rw [E.mass_step,show E.degree k+(E.degree u+E.mass q+d)=E.degree v+(E.mass q+d) by omega]
    exact ih _ (by omega) _ _ _ _ (by omega) rfl

lemma first_price {u : Chain I K M} (e : Terms (P.Token E.mass n) b u) (l : n ≤ N) :
    Terms (P.Token E.mass n) (b*R) (E.first W I u) := by
  apply e.map
  rintro _ ⟨⟨i,_|⟨⟨k,j⟩,xs⟩⟩,z,d,g,r,rfl⟩
  · change Terms _ _ (E.first W I (root K i z))
    rw [E.first_root];exact Terms.empty
  · let q : Key I K := (j,xs)
    change E.mass (step i k q)+d=n at r
    rw [E.mass_step] at r
    change Terms _ _ (E.first W I (single (step i k q) z))
    rw [← E.prepend_single,E.first_prepend,show n=E.mass q+(E.degree k+d) by omega]
    exact P.post_width E.mass _ g _ (by omega)

lemma pick_price (ys : List J) (p : Key I K) {z : M} (e : P.mark d z)
    (l : E.mass p + d ≤ N) :
    Terms (P.Token E.mass (E.mass p+d)) (R^(p.2.length+ys.length+1))
      (E.pick W π keep ys (single p z)) := by
  cases ys with
  | nil => rw [E.pick_nil];exact Terms.empty
  | cons y ys =>
    obtain ⟨k,a,b⟩ := P.unit
    have r := P.via_price π keep y (y::ys) k p e (by omega)
    rw [b,a,zero_add] at r
    rw [E.pick_eq W π keep y,pow_succ]
    exact P.first_price r l

lemma pick_total {h : I → ℕ} {ys : List J} {p : Key I K} {z : M} (e : P.mark d z)
    (s : Strict h (vertices p)) (a : Align h π (vertices p) ys) (r : ys.length=(vertices p).length)
    (l : E.wt p + d ≤ N) :
    Terms (P.Token E.wt (E.wt p+d)) (R^(p.2.length*2+2))
      (E.pick W π keep ys (single p z)) := by
  have b := P.pick_price π keep ys p e (weight p l)
  have eq : p.2.length+ys.length+1=p.2.length*2+2 := by
    rw [r,vertices,List.length_cons,List.length_map];omega
  rw [eq] at b
  apply on_support b
  rintro _ ⟨q,u,k,g,t,rfl⟩
  refine ⟨_,_,rfl,fun hq => ⟨q,u,k,g,?_,rfl⟩⟩
  have v := E.pick_line W keep s a z q hq
  rw [← v] at r
  simp only [vertices,List.length_cons,List.length_map] at r
  rw [E.wt_mass,E.wt_mass];omega

end Price
end HaefligerThurston.Paths
