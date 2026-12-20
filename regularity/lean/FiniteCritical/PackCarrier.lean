import FiniteCritical.PackInverse
import FiniteCritical.PackShift
import FiniteCritical.CriticalShiftCore

/-!
# From the affine slot construction to the abstract shift identities

The same radius works for all carriers, their inverses and the shift. All
derivative bounds are in the pointwise Size convention of RapidNorm.
-/

noncomputable section
namespace Critical.Pack
open Equiv Metric Set
open scoped ContDiff
open FiniteOrderTools

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l p R C : ℝ} {z : E} {r : ℕ} {f : ℕ → Perm E} {U : Perm E}

def radius (z : E) (R : ℝ) := 2 * ‖z‖ + R + 2

omit [NormedSpace ℝ E] in
theorem radius_out (x z : E) (hx : radius z R < ‖x‖) :
    x ∉ closedBall z (‖z‖+R+1+1) := by
  rw [mem_closedBall,dist_eq_norm]
  unfold radius at hx
  linarith [norm_sub_norm_le x z]

theorem reads_inside (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (hu : Shift.Reads (closedBall (0:E) R) (frame z l hl) f U) :
    Rapid.Inside U (radius z R) := by
  intro x hx
  apply hu.away
  intro hm
  obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hm
  exact radius_out x z hx (closedBall_subset_closedBall (by linarith)
    (slot_subset hl hl' hR z j hj))

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- A single choice of charts and smooth compact shift before seeing the
permutations to be packed. -/
theorem exists_track (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (r : ℕ) (hp : p < 1) (hR : 0 ≤ R) :
    ∃ (l : ℝ) (hl : 0 < l) (z : E) (T : Perm E),
      l < 1 ∧ p < l^(r-1) ∧ l * (‖z‖+R) < ‖z‖-R ∧
      Shift.Track (closedBall (0:E) R) (frame z l hl) T ∧
      Rapid.Inside T (radius z R) ∧ ContDiff ℝ ∞ (T : E → E) ∧
      ContDiff ℝ ∞ ((T⁻¹ : Perm E) : E → E) := by
  obtain ⟨l,hl,hl',hq⟩ := exists_ratio p hp r
  obtain ⟨z,hs⟩ := exists_center E hl' R
  obtain ⟨T,hc,hi,hstep,hf⟩ := smooth_shift hl hl'.le z hR
  refine ⟨l,hl,z,T,hl',hq,hs,⟨?_,?_,hstep⟩,fun x hx => hf x (radius_out x z hx),hc,hi⟩
  · intro x _
    rw [frame_zero]
    rfl
  · intro j
    have d := slots_disjoint hl hl'.le hR hs (show 0 ≠ j+1 by omega)
    have h0 : slot z l hl R 0 = closedBall 0 R := by
      ext x
      rw [mem_slot_iff,frame_zero]
      rfl
    dsimp only at d
    rw [h0] at d
    exact d

theorem read (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (hs : l * (‖z‖+R) < ‖z‖-R) (hr : 1 ≤ r)
    (hp : 0 ≤ p) (hq : p < l^(r-1)) (hC : 0 ≤ C) (hsmall : C < 1)
    (hf : ∀ j, Shift.Supported (closedBall (0:E) R) (f j))
    (hc : ∀ j, ContDiff ℝ r (f j : E → E)) (hb : ∀ j, Rapid.Size (disp (f j)) r (C*p^j)) :
    ∃ U : Perm E,
      Shift.Reads (closedBall (0:E) R) (frame z l hl) f U ∧
      Rapid.Inside U (radius z R) ∧ ContDiff ℝ r (U : E → E) ∧
      ContDiff ℝ r ((U⁻¹ : Perm E) : E → E) ∧ Rapid.Size (disp U) r C := by
  obtain ⟨U,hon,hoff,hreg,_,hsize⟩ := exists_pack hl hl' hR hs hr hp hq hC hf hc
    (fun j => size_iff.mpr (hb j))
  have hread : Shift.Reads (closedBall (0:E) R) (frame z l hl) f U := ⟨hon,hoff⟩
  have hU := size_iff.mp hsize
  exact ⟨U,hread,reads_inside hl hl' hR hread,hreg,inv_regular hr hreg hU hsmall,hU⟩

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem next_regular (hc : ∀ j, ContDiff ℝ r (f j : E → E)) :
    ∀ j, ContDiff ℝ r (Shift.next f j : E → E)
  | 0 => contDiff_id
  | j+1 => hc j

omit [Nontrivial E] [FiniteDimensional ℝ E] in
theorem next_bound (hp : 0 < p) (hC : 0 ≤ C)
    (hb : ∀ j, Rapid.Size (disp (f j)) r (C*p^j)) :
    ∀ j, Rapid.Size (disp (Shift.next f j)) r (C/p*p^j) := by
  intro j
  cases j with
  | zero =>
    have he : disp (Shift.next f 0) = (0 : E → E) := by
      funext x
      exact sub_self x
    rw [he]
    intro x i _
    rw [iteratedFDeriv_zero,Pi.zero_apply,norm_zero]
    positivity
  | succ j =>
    rw [show C/p*p^(j+1) = C*p^j by rw [pow_succ]; field_simp]
    exact hb j

theorem read_next (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (hs : l * (‖z‖+R) < ‖z‖-R) (hr : 1 ≤ r)
    (hp : 0 < p) (hq : p < l^(r-1)) (hC : 0 ≤ C) (hsmall : C < p)
    (hf : ∀ j, Shift.Supported (closedBall (0:E) R) (f j))
    (hc : ∀ j, ContDiff ℝ r (f j : E → E)) (hb : ∀ j, Rapid.Size (disp (f j)) r (C*p^j)) :
    ∃ U : Perm E,
      Shift.Reads (closedBall (0:E) R) (frame z l hl) (Shift.next f) U ∧
      Rapid.Inside U (radius z R) ∧ ContDiff ℝ r (U : E → E) ∧
      ContDiff ℝ r ((U⁻¹ : Perm E) : E → E) ∧ Rapid.Size (disp U) r (C/p) :=
  read hl hl' hR hs hr hp.le hq (by positivity) ((div_lt_one hp).mpr hsmall)
    (Shift.next_supported hf) (next_regular hc) (next_bound hp hC hb)

end Critical.Pack
