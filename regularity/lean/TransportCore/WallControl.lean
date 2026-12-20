import TransportCore.WallBoundary

/-! Alexander–Whitney preserves componentwise vertex controls. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable {A : Type} [AddCommGroup A] {Q : AddSubgroup A}
  {S : Set X} {T : Set Y}

lemma cut_control (φ : Bil X Y A) (l : List (X × Y)) (e : l.length = n+1)
    (hl : ∀ p ∈ l, p ∈ S ×ˢ T)
    (h : ∀ i j, i+j=n → ∀ a ∈ supported S i, ∀ b ∈ supported T j, φ a b ∈ Q) :
    cut φ l ∈ Q := by
  induction l generalizing φ n with
  | nil => simp at e
  | cons p ps ih =>
    have hp := hl p (List.mem_cons_self ..)
    have u : simplex [p.1] ∈ supported S 0 := by
      apply AddSubgroup.subset_closure
      exact ⟨_,rfl,fun _ g => (List.mem_singleton.mp g).symm ▸ hp.1,rfl⟩
    have v : simplex ((p::ps).map Prod.snd) ∈ supported T n := by
      apply AddSubgroup.subset_closure
      refine ⟨_,by rw [List.length_map,e],?_,rfl⟩
      intro y hy
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hy
      exact (hl _ ha).2
    rw [cut]
    refine Q.add_mem (h 0 n (zero_add _) _ u _ v) ?_
    cases n with
    | zero =>
      rw [List.length_cons] at e
      rw [List.length_eq_zero_iff.mp (Nat.succ.inj e),cut]
      exact Q.zero_mem
    | succ n =>
      refine ih _ (Nat.succ.inj e) (fun a ha => hl _ (List.mem_cons_of_mem p ha)) ?_
      intro i j e a ha b hb
      exact h (i+1) j (by omega) _ (cone_supported hp.1 ha) b hb

lemma staircase_supported {z : Normal (X × Y)} (h : z ∈ supported (S ×ˢ T) n) :
    staircase X Y z ∈ supported (S ×ˢ T) n := by
  apply map_of_span _ h
  rintro _ ⟨l,e,u,rfl⟩
  rw [staircase,aw_simplex]
  apply cut_control pair l e u
  intro i j he a ha b hb
  rw [←he]
  exact pair_supported ha hb

lemma stair_eps (z : Normal (X × Y)) : eps _ (staircase X Y z) = eps _ z := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih ik => simp [ih,ik]
  | init p ps =>
    cases ps with
    | nil =>
      obtain ⟨x,y⟩ := p
      rw [staircase,aw_point,←pair_as_mix,mix_eps Prod.mk]
      simp
    | cons y ys =>
      have a := gen_degree p (y::ys)
      have h : simplex (p::y::ys) ∈ supported (Set.univ ×ˢ Set.univ) (ys.length+1) := by
        rw [Set.univ_prod_univ];exact a
      rw [supported_eps (staircase_supported h),eps_higher]

lemma stair_idem (z : Normal (X × Y)) :
    staircase X Y (staircase X Y z) = staircase X Y z := by
  let Q := ((staircase X Y) - AddMonoidHom.id _).ker
  suffices h : staircase X Y z ∈ Q from sub_eq_zero.mp h
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => rw [map_neg];exact Q.neg_mem ih
  | add _ _ ih ik => rw [map_add];exact Q.add_mem ih ik
  | init p ps =>
    rw [staircase,aw_simplex]
    refine cut_control pair _ (n:=ps.length) (S:=Set.univ) (T:=Set.univ) rfl
      (fun _ _ => ⟨trivial,trivial⟩) ?_
    intro _ _ _ a _ b _
    exact sub_eq_zero.mpr (retract pair a b)

end FiniteOrderTools.Refinement.Tuples
