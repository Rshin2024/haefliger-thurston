import FirstOrder.AFits
import FirstOrder.AFitBasic
import FirstOrder.AFace

/-! Budgets can be enlarged and the same budget controls all faces. -/

noncomputable section
namespace HTFirst.A
open FiniteTransport FiniteOrderTools.Placement.Linear FiniteOrderTools.Refinement

variable {n k : ℕ} {I : Type} {P Q : I → ℝ}

lemma fits_mono (h : P ≤ Q) : Fits (n := n) P ≤ Fits (n := n) Q := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨k, x, hx, rfl⟩
  exact gen_fits x fun i => (hx i).mono (h i)

lemma base_fits (n k : ℕ) (h : ∀ i, 0 ≤ P i) :
    Model.gen ((X n I).base k) ∈ Fits (n := n) P :=
  gen_fits (base n I k) fun i => fit_idle n k (h i)

lemma red_fits (x : Arr n I k) (h : ∀ i, 0 ≤ P i) (hx : ∀ i, Fit (P i) (x.val i)) :
    Model.red (M := X n I) (n := k) x ∈ Fits (n := n) P :=
  (Fits (n := n) P).sub_mem (gen_fits x hx) (base_fits n k h)

lemma fits_d {z : (X n I).A} (hz : z ∈ Fits (n := n) P) :
    (X n I).d z ∈ Fits (n := n) P := by
  apply map_of_span _ hz
  rintro _ ⟨k, x, hx, rfl⟩
  cases k with
  | zero =>
    rw [Model.d_vertex (M := X n I) x]
    exact AddSubgroup.zero_mem _
  | succ k =>
    rw [Model.d_succ (M := X n I) (n := k) x]
    refine AddSubgroup.sum_mem _ fun j _ => AddSubgroup.zsmul_mem _ ?_ _
    exact gen_fits (pull j.succAbove x) fun i => (hx i).face j

end HTFirst.A
