import TransportCore.WallConify

/-! A homogeneous chain homotopy from the normalized shuffle-splitting
composite to the identity, with componentwise support control. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


def deficit (F : Normal (X × Y) →+ Normal (X × Y)) :=
  (AddMonoidHom.id _) - staircase X Y - F.comp (d (X × Y))

def prismEZ (X Y : Type) : ℕ → Normal (X × Y) →+ Normal (X × Y)
  | 0 => 0
  | n+1 => conify (deficit (prismEZ X Y n))

lemma deficit_val (F : Normal (X × Y) →+ Normal (X × Y)) (z : Normal (X × Y)) :
    deficit F z = z - staircase X Y z - F (d _ z) := rfl

lemma prismEZ_eps (z : Normal (X × Y)) (n : ℕ) : eps _ (prismEZ X Y n z) = 0 := by
  cases n with
  | zero => simp [prismEZ]
  | succ n => rw [prismEZ,eps_conify]

lemma deficit_eps (z : Normal (X × Y)) (n : ℕ) :
    eps _ (deficit (prismEZ X Y n) z) = 0 := by
  rw [deficit_val,map_sub,map_sub,stair_eps,prismEZ_eps,sub_self,sub_zero]

theorem prismEZ_eq {z : Normal (X × Y)} (h : z ∈ level (X × Y) n) :
    d _ (prismEZ X Y (n+1) z) = deficit (prismEZ X Y n) z := by
  induction n generalizing z with
  | zero =>
    change d _ (conify (deficit (prismEZ X Y 0)) z) = _
    apply conify_contraction _ _ _ (fun w => deficit_eps w 0) h
    intro w hw
    simp only [deficit_val,map_sub,staircase_boundary,d_bottom hw,map_zero,sub_zero,sub_self]
  | succ n ih =>
    rw [prismEZ]
    apply conify_contraction _ _ _ (fun w => deficit_eps w (n+1)) h
    intro w hw
    rw [deficit_val,map_sub,map_sub,staircase_boundary,ih (d_level hw),deficit_val,
      d_sq,map_zero,sub_zero,sub_self]

theorem prismEZ_boundary {z : Normal (X × Y)} (h : z ∈ level (X × Y) n) :
    d _ (prismEZ X Y (n+1) z) + prismEZ X Y n (d _ z) = z - staircase X Y z := by
  rw [prismEZ_eq h,deficit_val,sub_add_cancel]

lemma d_support {S : Set X} {a : Normal X} (h : a ∈ supported S (n+1)) :
    d X a ∈ supported S n := by
  apply map_of_span _ h
  rintro _ ⟨l,e,k,rfl⟩
  rw [simplex,d_q,boundary_word]
  apply map_words _ (faces_words l)
  intro t p
  exact AddSubgroup.subset_closure ⟨t,by have := p.length;omega,
    fun _ h => k _ (p.mem h),rfl⟩

theorem prismEZ_support {S : Set X} {T : Set Y} {z : Normal (X × Y)}
    (h : z ∈ supported (S ×ˢ T) n) :
    prismEZ X Y (n+1) z ∈ supported (S ×ˢ T) (n+1) := by
  induction n generalizing z with
  | zero =>
    rw [prismEZ]
    refine conify_grade _ ?_ h
    intro w hw
    rw [deficit_val,prismEZ,AddMonoidHom.zero_apply,sub_zero]
    exact AddSubgroup.sub_mem _ hw (staircase_supported hw)
  | succ n ih =>
    rw [prismEZ]
    refine conify_grade _ ?_ h
    intro w hw
    rw [deficit_val]
    exact AddSubgroup.sub_mem _ (AddSubgroup.sub_mem _ hw (staircase_supported hw))
      (ih (d_support hw))

end FiniteOrderTools.Refinement.Tuples
