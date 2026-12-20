import FirstOrder.LMatch
import FirstOrder.MIndex
import FirstOrder.AFits
import FirstOrder.AFitBasic

/-!
# Fitting after copying or extending by idle rows

The scale budget is compared before applying a chart. An occupied
row fits by monotonicity and a blank row fits at any nonnegative cost.
The support conclusion holds for both directions of retimed transport.
-/

noncomputable section
namespace HTFirst.Local

open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n k : ℕ} {I J T : Type} {Q : J → ℝ}

theorem fit_copy (L : A.Place n I T) (h : I × T → Option J)
    (hf : ∀ u, (h ⁻¹' {some u}).Finite)
    (size : ∀ i t u, h (i,t) = some u → Q u ≤ L.P (i,t))
    (x : Arr n J k) (hx : ∀ u, A.Fit (Q u) (x.val u)) :
    ∀ z, A.Fit (L.P z) (((copySome n h hf).f x).val z) := by
  rintro ⟨i,t⟩
  change A.Fit (L.P (i,t)) ((h (i,t)).elim (idle n k) x.val)
  cases e : h (i,t) with
  | none => exact A.fit_idle n k (zero_le_one.trans (L.hP (i,t)))
  | some u => exact (hx u).mono (size i t u e)

theorem fits_copy (L : A.Place n I T) (h : I × T → Option J)
    (hf : ∀ u, (h ⁻¹' {some u}).Finite)
    (size : ∀ i t u, h (i,t) = some u → Q u ≤ L.P (i,t))
    {z : (X n J).A} (hz : z ∈ A.Fits (n:=n) Q) :
    (copySome n h hf).linear z ∈ A.Fits (n:=n) L.P := by
  refine A.fits_induction
    (p := fun w => (copySome n h hf).linear w ∈ A.Fits (n:=n) L.P) hz ?_ ?_ ?_ ?_
  · intro j x hx
    erw [Model.Map.linear_gen]
    exact A.gen_fits _ (fit_copy L h hf size x hx)
  · rw [map_zero]
    exact AddSubgroup.zero_mem _
  · intro a b ha hb
    rw [map_add]
    exact AddSubgroup.add_mem _ ha hb
  · intro a ha
    rw [map_neg]
    exact AddSubgroup.neg_mem _ ha

theorem fixes {P : ℝ} {u : Row n k} (hu : A.Fit P u) (a b : Δ k) (y : E n)
    (hy : P < ‖y‖) : u.val (A.rho a) (A.rho b) y = y := by
  obtain ⟨F,hF⟩ := hu k le_rfl id
  rw [FiniteTransport.identity] at hF
  exact sub_eq_zero.mp ((hF.value a b y).symm.trans (hF.off _ hy))

theorem stays {P : ℝ} {u : Row n k} (hu : A.Fit P u) (a b : Δ k) (y : E n)
    (hy : ‖y‖ ≤ P) : ‖u.val (A.rho a) (A.rho b) y‖ ≤ P := by
  by_contra! he
  have h := u.property.composition (A.rho a) (A.rho b) (A.rho a) y
  rw [fixes hu b a _ he,u.property.identity] at h
  rw [h] at he
  exact he.not_ge hy

end HTFirst.Local
