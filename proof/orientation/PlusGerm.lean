import PlusGermRetraction
import PlainCompareZero
import DirectAnswer

/-!
# Smooth Haefliger–Thurston for the orientation-preserving subnerve

The forgetful map of framed fibers admits a global continuous retraction.
Hence the connectivity and literal round-sphere extensions transfer.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus
open scoped Topology unitInterval

theorem up_to (n : ℕ) (hn : 0 < n) : Direct.UpTo (Fiber n) (2*n) := by
  intro i hi f
  obtain ⟨y,h⟩ := Direct.rim_null hn (HaefligerThurston.smooth n hn) i hi
    ((forget n).comp f)
  have e : (retract n).comp ((forget n).comp f) = f :=
    ContinuousMap.ext fun x => retract_forget (f x)
  have he := (ContinuousMap.Homotopic.refl (retract n)).comp h
  rw [e] at he
  exact ⟨retract n y,he⟩

lemma zero_joined (x y : Fiber 0) : Joined x y := by
  let e := PlainHaefliger.fiberHomeo 0
  have a := PlainHaefliger.Zero.path (e.symm (forget 0 x))
  have b := PlainHaefliger.Zero.path (e.symm (forget 0 y))
  have h := ((a.trans b.symm).map e.continuous).map (retract 0).continuous
  simpa only [e.apply_symm_apply,retract_forget] using h

/-- The assertion includes all basepoints and degree zero. -/
def Question : Prop :=
  ∀ n : ℕ, ∀ x : Fiber n, ∀ i : ℕ, i ≤ 2*n →
    Subsingleton (HomotopyGroup.Pi i (Fiber n) x)

theorem answer : Question := by
  intro n x i hi
  rcases Nat.eq_zero_or_pos n with rfl|hn
  · have e : i = 0 := by omega
    subst i
    let _ : PathConnectedSpace (Fiber 0) := ⟨⟨point 0⟩,zero_joined⟩
    exact HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton
  exact (up_to n hn).all_points x i hi

theorem extend {n i : ℕ} (hn : 0 < n) (hi : i ≤ 2*n)
    (f : C(↥(Metric.sphere (0 : Model (i+1)) 1),Fiber n)) :
    ∃ g : C(↥(Metric.closedBall (0 : Model (i+1)) 1),Fiber n),
      ∀ z : ↥(Metric.sphere (0 : Model (i+1)) 1),
        g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z := by
  obtain ⟨g,hg⟩ := DirectQuestion.extend n hn i hi ((forget n).comp f)
  exact ⟨(retract n).comp g,fun z => (congrArg (retract n) (hg z)).trans
    (retract_forget (f z))⟩

end HaefligerThurston.Geometric.Plus
