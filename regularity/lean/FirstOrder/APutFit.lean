import FirstOrder.APutPlace
import FirstOrder.AFits
import FirstOrder.AFitBasic
import FirstOrder.MIndex

/-! Extension by idle columns preserves the fitted subgroup. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools.Placement.Linear

variable {n k : ℕ} {I D T : Type}

theorem put_fit_row (L : Place n I T) (e : D ↪ T) (x : Arr n (I × D) k)
    (hx : ∀ j, Fit ((L.restrict e).P j) (x.val j)) :
    ∀ j, Fit (L.P j) (((put n I e).f x).val j) := by
  rintro ⟨i,t⟩
  by_cases ht : t ∈ Set.range e
  · obtain ⟨d,rfl⟩ := ht
    rw [put_apply]
    exact hx (i,d)
  · rw [put_out e x i t ht]
    exact fit_idle n k (zero_le_one.trans (L.hP (i,t)))

theorem put_fit (L : Place n I T) (e : D ↪ T) {z : (X n (I × D)).A}
    (hf : z ∈ Fits (n := n) (L.restrict e).P) :
    (put n I e).linear z ∈ Fits (n := n) L.P := by
  apply FiniteOrderTools.Refinement.map_of_span _ hf
  rintro _ ⟨k,x,hx,rfl⟩
  rw [(put n I e).linear_gen (n := k) x]
  exact gen_fits _ (put_fit_row L e x hx)

end HTFirst.A
