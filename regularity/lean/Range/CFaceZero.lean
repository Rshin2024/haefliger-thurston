import Range.CFace

/-! Cancellation of integral Moore chains on every proper vertex restriction,
including tests defined only on the finite support of the chain. -/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear
open Finsupp

variable {M : Model} {p k : ℕ} {z : M.C p}

theorem pullLin_eq_sum (u : Fin (k+1) → Fin (p+1)) (z : M.C p) :
    pullLin M u z = ∑ x ∈ z.support, z x • Model.basis (M.pull x u) := by
  rw [pullLin, linearCombination_apply]
  rfl

/-- The vertex map may repeat or reorder vertices. Missing a single vertex suffices. -/
theorem Moore.pull_eq_zero (hz : Moore M z) (u : Fin (k+1) → Fin (p+1))
    (hu : ¬ Function.Surjective u) : pullLin M u z = 0 := by
  cases p with
  | zero => exact (hu (fun i => ⟨0, by apply Fin.ext; omega⟩)).elim
  | succ p =>
    obtain ⟨i, hi⟩ := not_forall.mp hu
    have hv (a : Fin (k+1)) : ∃ b, i.succAbove b = u a :=
      Fin.exists_succAbove_eq (fun h => hi ⟨a, h⟩)
    choose v h using hv
    have he : i.succAbove ∘ v = u := funext h
    rw [← he, ← pullLin_comp, show pullLin M i.succAbove z = 0 from hz.face i,
      map_zero]

variable {A : Type*} [AddCommGroup A]

/-- A test constant on the fibers of a proper pullback need only satisfy
this compatibility at the finitely many labels that occur. -/
theorem Moore.sum_eq_zero (hz : Moore M z) (u : Fin (k+1) → Fin (p+1))
    (hu : ¬ Function.Surjective u) (F : M.obj p → A)
    (hF : ∀ x ∈ z.support, ∀ y ∈ z.support, M.pull x u = M.pull y u → F x = F y) :
    ∑ x ∈ z.support, z x • F x = 0 := by
  classical
  let P := fun q : M.obj k => ∃ x ∈ z.support, M.pull x u = q
  let G := fun q => if h : P q then F h.choose else 0
  have hG (x : M.obj p) (hx : x ∈ z.support) : G (M.pull x u) = F x := by
    have h : P (M.pull x u) := ⟨x, hx, rfl⟩
    rw [show G (M.pull x u) = F h.choose by exact dite_eq_left h]
    exact hF _ h.choose_spec.1 x hx h.choose_spec.2
  have he := congrArg (linearCombination ℤ G) (hz.pull_eq_zero u hu)
  rw [pullLin_eq_sum, map_sum, map_zero] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro x hx
  rw [map_zsmul, Model.basis, linearCombination_single, one_smul, hG x hx]

theorem Moore.face_sum_eq_zero {z : M.C (p+1)} (hz : Moore M z) (i : Fin (p+2))
    (F : M.obj (p+1) → A)
    (hF : ∀ x ∈ z.support, ∀ y ∈ z.support,
      M.pull x i.succAbove = M.pull y i.succAbove → F x = F y) :
    ∑ x ∈ z.support, z x • F x = 0 :=
  hz.sum_eq_zero i.succAbove (fun h => by
    obtain ⟨j, hj⟩ := h i
    exact Fin.succAbove_ne i j hj) F hF

/-- The summand can also be supplied on the support subtype itself. -/
theorem Moore.support_sum_eq_zero (hz : Moore M z) (u : Fin (k+1) → Fin (p+1))
    (hu : ¬ Function.Surjective u) (F : z.support → A)
    (hF : ∀ x y : z.support, M.pull x.val u = M.pull y.val u → F x = F y) :
    ∑ x ∈ z.support.attach, z x.val • F x = 0 := by
  classical
  let G := fun x => if hx : x ∈ z.support then F ⟨x, hx⟩ else 0
  have hG : ∀ x ∈ z.support, ∀ y ∈ z.support, M.pull x u = M.pull y u → G x = G y := by
    intro x hx y hy h
    simp only [G, dite_eq_left hx, dite_eq_left hy]
    exact hF ⟨x, hx⟩ ⟨y, hy⟩ h
  have he := hz.sum_eq_zero u hu G hG
  rw [← Finset.sum_attach] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro x _
  simp only [G, dite_eq_left x.property]

end HTRange
