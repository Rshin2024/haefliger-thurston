import RankWeyl

/-! Commuting sums and adjugate-weighted off-diagonal actions. -/
noncomputable section
namespace HaefligerThurston.Rank
open Module Matrix
variable {M : Type} [AddCommGroup M] [Module ℝ M] {D E : End ℝ M}

lemma nil_sum_iter (com : Commute D E) (v : M) (a b : ℕ)
    (ha : (D^a) v = 0) (hb : (E^b) v = 0) :
    ((D+E)^(a+b)) v = 0 := by
  induction a generalizing b v with
  | zero =>
    rw [pow_zero, End.one_apply] at ha;rw [ha,map_zero]
  | succ a ih =>
    induction b generalizing v with
    | zero =>
      rw [pow_zero,End.one_apply] at hb;rw [hb,map_zero]
    | succ b ik =>
      rw [pow_succ, End.mul_apply] at ha hb
      have h1 : (E^(b+1)) (D v) = 0 := by
        rw [← End.mul_apply, (com.symm.pow_left (b+1)).eq, End.mul_apply,pow_succ, End.mul_apply,hb,map_zero]
      have h2 : (D^(a+1)) (E v) = 0 := by
        rw [← End.mul_apply,(com.pow_left (a+1)).eq,End.mul_apply,pow_succ,End.mul_apply,ha,map_zero]
      rw [←Nat.add_assoc (a+1) b 1, pow_succ,End.mul_apply,LinearMap.add_apply,map_add,ik _ h2 hb,
        show a+1+b = a+(b+1) by omega,ih _ _ ha h1,add_zero]

lemma LocNil.add (hD : LocNil D) (hE : LocNil E) (com : Commute D E) :
    LocNil (D+E) := by
  intro v
  obtain ⟨a,ha⟩ := hD v
  obtain ⟨b,hb⟩ := hE v
  rw [←End.coe_pow] at ha hb
  exact ⟨a+b,by rw [←End.coe_pow];exact nil_sum_iter com _ _ _ ha hb⟩

lemma LocNil.mul_right (hE : LocNil E) (com : Commute D E) : LocNil (D*E) := by
  intro v
  obtain ⟨a,ha⟩ := hE v
  rw [←End.coe_pow] at ha
  exact ⟨a,by rw [←End.coe_pow,com.mul_pow,End.mul_apply,ha,map_zero]⟩

lemma LocNil.sum {ι : Type} (f : ι → End ℝ M) (s : Finset ι) (hf : ∀ i, LocNil (f i))
    (hc : ∀ i j, Commute (f i) (f j)) : LocNil (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact fun _ => ⟨1,rfl⟩
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hf i).add ih (Commute.sum_right _ _ _ (fun j _ => hc i j))

variable {R J A : Type} [CommRing A] [DecidableEq R] [DecidableEq J] [Fintype J] {r : ℕ}
namespace Weyl
variable (W : Weyl R J A M) (p : Pivot R J r)

def adapted (j : Other p.row) (b : Fin r) :=
  ∑ a, W.cofactor p b a * W.theta (p.row a) j.val 0

theorem adapted_nil (j : Other p.row) (b : Fin r) : LocNil (W.adapted p j b) := by
  apply LocNil.sum
  · intro a
    exact (W.nil _ _ (j.property a)).mul_right ((W.lowerComm p (p.row a) j 0).2 b a).symm
  · intro a a'
    apply Commute.mul_left <;> apply Commute.mul_right
    · exact coefficient_commute _ _ _
    · exact ((W.lowerComm p (p.row a') j 0).2 b a).symm
    · exact (W.lowerComm p (p.row a) j 0).2 b a'
    · exact W.same_column _ _ _ (j.property a) (j.property a')
end Weyl
end HaefligerThurston.Rank
