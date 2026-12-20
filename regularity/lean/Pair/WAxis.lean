import Pair.WSeq

/-! At the identity actor the normalized frequency gives exactly the
tensor direction. Each tensor coordinate is therefore one scalar mask. -/

noncomputable section
namespace HTPair
open Filter

variable {d : Shape} {n : ℕ} {z : Cell d n → Tone d}

theorem Grid.tensor_one_read (G : Grid d n) (hz : ∀ j, Valid n (z j))
    (i : Fin d.p) (y : E d) (l : Ind d) :
    G.tensor z i 1 y l = G.read z i 1 (fun _ _ q => power (unit d q) l) y := by
  have hd : fderiv ℝ ((1 : D d) : E d → E d) y = ContinuousLinearMap.id ℝ (E d) := by
    change fderiv ℝ (id : E d → E d) y = _
    rw [fderiv_id]
  have hj : jac (1 : D d) y = 1 := by
    rw [jac, hd]
    exact LinearMap.det_id
  rw [Grid.tensor, Grid.read, hj, one_mul]
  apply Finset.sum_congr rfl
  intro j _
  have ht : trans (ContinuousLinearMap.id ℝ (E d)) (z j).θ = (z j).θ := by
    ext k
    change inner ℝ (z j).θ (basis k) = (z j).θ k
    simp [basis, EuclideanSpace.inner_single_right]
  rw [hd, ht, dual, (hz j).unit, one_pow, inv_one, one_smul, ← (hz j).dir]

variable {x : E d} {r δ β a L : ℝ}

theorem WSeq.axis_approx (S : WSeq x r δ β a L) (i : Fin d.p) (l : Ind d) :
    errScalar (fun m y => form (S.f i m) y l -
      (S.G m).read (S.z m) i 1 (fun _ _ q => power (unit d q) l) y) := by
  intro ε he
  filter_upwards [S.hη.eventually (gt_mem_nhds he)] with m hm
  intro y
  rw [← (S.G m).tensor_one_read (S.valid m) i y l, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm (form (S.f i m) y - (S.G m).tensor (S.z m) i 1 y) l).trans
    ((S.approx m i y).trans hm.le)

end HTPair
