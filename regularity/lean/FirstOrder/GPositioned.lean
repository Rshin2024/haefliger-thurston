import FirstOrder.GSequence
import FirstOrder.GTelescope
import FirstOrder.GBudget
import FirstOrder.MJoint

/-!
# Positional correction of the order-one tower

The budget may grow arbitrarily with the stage. The number of visits to
one address has a common bound from the positional correction theorem.
-/
noncomputable section
namespace HTFirst.Time
open FiniteOrderTools.Placement.Linear FiniteOrderTools.Paths.Pos
open FiniteOrderTools.Refinement.Tuples
variable {n p : ℕ} {I : Type}

private theorem prepared (x : (X n I).A) (h : x ∈ (X n I).grade p) (hx : (X n I).d x = 0) :
    ∃ (z v : ℕ → (X n I).A), z 0 = x ∧ (∀ i, (X n I).d (z i) = 0) ∧
      (∀ i, (X n I).d (v i) = z i - z (i+1)) ∧
      (∀ i, ∃ D, Terms (Item p i (p+1)) D (step z v i)) ∧
      ∃ D, Terms (Item p 0 p) D (V 0 x) := by
  cases p with
  | zero =>
    rw [Model.grade_zero,AddSubgroup.mem_bot] at h
    subst x
    refine ⟨0,0,rfl,by simp,by simp,?_,?_⟩
    · intro i
      exact ⟨0,by simp only [step,Pi.zero_apply,map_zero,zero_add]; exact Terms.zero⟩
    · rw [map_zero]
      exact ⟨0,Terms.zero⟩
  | succ p =>
    obtain ⟨z,v,hz,hc,hs,hv,ht⟩ := successive _ (extract_cycle x h hx)
    have at_zero : clean (z 0) = x := by
      rw [hz]
      unfold clean
      erw [Model.insert_extract ((X n I).grade_le _ h),Model.clean_grade h]
    refine ⟨fun i => clean (z i), fun i => clean (v i), at_zero, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [clean_d,hc,clean_zero]
    · intro i
      rw [clean_d,hv,clean_sub]
    · intro i
      obtain ⟨D,hD⟩ := budget_V (p := p+1) (v i) le_rfl (ht i)
      obtain ⟨E,hE⟩ := budget_H (p := p+1) (i := i) (z (i+1)) le_rfl (hs (i+1))
      exact ⟨D+E,hD.add hE⟩
    · rw [← at_zero]
      exact budget_V (z 0) (Nat.le_succ _) (hs 0)

/-- The prescribed reduced cycle occurs at stage zero and the single root address. -/
theorem positioned (z : (X n I).A) (h : z ∈ (X n I).grade p) (hz : (X n I).d z = 0) :
    ∃ R D M y, (stage n I p).Mixed (p+1) R D M y ∧
      (stage n I p).boundary y = Stage.seed (V 0 z) := by
  obtain ⟨u,v,h0,hu,hv,hb,D,hr⟩ := prepared z h hz
  choose M hM using hb
  have e := telescopes p u v hu hv
  rw [h0] at e
  have closed : (stage n I p).d (V 0 z) = 0 := by
    change d n I (V 0 z) = 0
    rw [d_V,hz,map_zero]
  obtain ⟨y,hy,he,_⟩ := (stage n I p).positioned
    (r := p) (u := step u v) (M := M) (D := D) hM e hr closed
  exact ⟨_,_,_,y,hy,he⟩

#print axioms positioned
end HTFirst.Time
