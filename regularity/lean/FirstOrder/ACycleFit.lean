import FirstOrder.MIndex
import FirstOrder.AFits
import FirstOrder.AFitBasic

/-! Fitted chains supported in a single column of a placement. -/
noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools.Placement.Linear FiniteOrderTools.Refinement

variable {n k : ℕ} {I T : Type}

lemma root_fit_rows (L : Place n I T) (t : T) (x : Arr n I k)
    (hx : ∀ i, Fit (L.P (i,t)) (x.val i)) :
    ∀ s, Fit (L.P s) (((root n I t).f x).val s) := by
  rintro ⟨i,s⟩
  by_cases hs : s = t
  · subst s
    rw [root_apply]
    exact hx i
  · rw [root_out t x i s hs]
    exact fit_idle n k (zero_le_one.trans (L.hP _))

/-- Extending a fitted chain by idle columns respects the placement budget. -/
theorem root_fits (L : Place n I T) (t : T) {z : (X n I).A}
    (hf : z ∈ Fits (n := n) (fun i => L.P (i,t))) :
    (root n I t).linear z ∈ Fits (n := n) L.P := by
  apply map_of_span _ hf
  rintro _ ⟨k,x,hx,rfl⟩
  rw [(root n I t).linear_gen (n := k) x]
  exact gen_fits _ (root_fit_rows L t x hx)

end HTFirst.A
