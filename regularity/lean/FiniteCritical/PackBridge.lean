import FiniteCritical.PackCarrier
import FiniteCritical.PackColumns
import FiniteCritical.CriticalShift

/-!
# The analytic and group interfaces for the final word

Use columns for the ordered tails. The track is chosen independently of
the maps to be read. The main output bounded gives a finite group identity
with uniform bounds on both entries of the row commutators.
-/

noncomputable section
namespace Critical.Pack
open Equiv Metric Set
open scoped commutatorElement
open FiniteOrderTools

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {l p R C B ε : ℝ} {z : E} {r : ℕ} {f : ℕ → Perm E} {U : Perm E}

omit [NormedSpace ℝ E] in
theorem radius_ge (z : E) (R : ℝ) : R ≤ radius z R := by
  unfold radius
  linarith [norm_nonneg z]

omit [NormedSpace ℝ E] in
theorem supported_of_inside (hu : Rapid.Inside U R) :
    Shift.Supported (closedBall (0:E) R) U := by
  intro x hx
  rw [mem_closedBall,dist_zero_right] at hx
  exact hu x (lt_of_not_ge hx)

variable [FiniteDimensional ℝ E] [Nontrivial E]

theorem track (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [Nontrivial E] (r : ℕ) (hp : p < 1) (hR : 0 ≤ R) :
    ∃ (l : ℝ) (hl : 0 < l) (z : E) (T : Perm E),
      l < 1 ∧ p < l^(r-1) ∧ l * (‖z‖+R) < ‖z‖-R ∧
      Shift.Track (closedBall (0:E) R) (frame z l hl) T ∧ Actor (radius z R) T := by
  obtain ⟨l,hl,z,T,hl',hq,hs,ht,hi,hT,hT'⟩ := exists_track E r hp hR
  exact ⟨l,hl,z,T,hl',hq,hs,ht,supported_of_inside hi,hT,hT'⟩

theorem carrier (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (hs : l * (‖z‖+R) < ‖z‖-R) (hr : 1 ≤ r)
    (hp : 0 ≤ p) (hq : p < l^(r-1)) (hsmall : C < 1)
    (hf : ∀ j, Small r R (C*p^j) (f j)) :
    ∃ U : Perm E, Shift.Reads (closedBall (0:E) R) (frame z l hl) f U ∧
      Small r (radius z R) C U := by
  have hC : 0 ≤ C := by simpa using (hf 0).nonneg
  obtain ⟨U,h,hi,hc,hci,hb⟩ := read (f:=f) hl hl' hR hs hr hp hq hC hsmall
    (fun j => (hf j).supp) (fun j => (hf j).regular) (fun j => (hf j).size)
  exact ⟨U,h,supported_of_inside hi,hc,hci,hb⟩

theorem next_carrier (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (hs : l * (‖z‖+R) < ‖z‖-R) (hr : 1 ≤ r)
    (hp : 0 < p) (hq : p < l^(r-1)) (hsmall : C < p)
    (hf : ∀ j, Small r R (C*p^j) (f j)) :
    ∃ U : Perm E, Shift.Reads (closedBall (0:E) R) (frame z l hl) (Shift.next f) U ∧
      Small r (radius z R) (C/p) U := by
  have hC : 0 ≤ C := by simpa using (hf 0).nonneg
  obtain ⟨U,h,hi,hc,hci,hb⟩ := read_next (f:=f) hl hl' hR hs hr hp hq hC hsmall
    (fun j => (hf j).supp) (fun j => (hf j).regular) (fun j => (hf j).size)
  exact ⟨U,h,supported_of_inside hi,hc,hci,hb⟩

/-- Geometric column tails with explicit uniform bounds, using only the
forward Size estimate and regularity of each letter. -/
theorem exists_columns (hr : 1 ≤ r) (he : 0 ≤ ε) (hs : ε ≤ threshold r)
    (hf : ∀ j, Shift.Supported (closedBall (0:E) R) (f j))
    (hc : ∀ j, ContDiff ℝ r (f j : E → E))
    (hb : ∀ j, Rapid.Size (disp (f j)) r (ε * (1/2)^j)) :
    ∃ v : ℕ → Perm E, (∀ j, v j = f j * v (j+1)) ∧
      (∀ j, Small r R (factor r * ε * (1/2)^j) (v j)) := by
  refine columns hr he hs (fun j => ⟨hf j,hc j,?_,hb j⟩)
  have h := Column.letter_le he hs j
  have h0 := (hb j 0).nonneg
  have h1 := mul_le_mul_of_nonneg_right (Calculus.cost_ge r) h0
  apply inv_regular hr (hc j) (hb j)
  unfold Column.letter Column.decay at h
  linarith

variable {ι : Type*} {T : Perm E} {x y : ι → ℕ → Perm E}

theorem bounded (hl : 0 < l) (hl' : l ≤ 1) (hR : 0 ≤ R)
    (hs : l * (‖z‖+R) < ‖z‖-R) (hr : 1 ≤ r)
    (hp : 0 < p) (hq : p < l^(r-1))
    (ht : Shift.Track (closedBall (0:E) R) (frame z l hl) T)
    (is : List ι) (hB : B < 1) (hC : C < p)
    (hf : ∀ j, Small r R (B*p^j) (f j))
    (hx : ∀ i j, Small r R (C*p^j) (x i j))
    (hy : ∀ i j, Small r R (C*p^j) (y i j))
    (step : ∀ j, f j = Word.word is (fun i => x i j) (fun i => y i j) * f (j+1)) :
    ∃ (U : Perm E) (A D : ι → Perm E),
      f 0 = ⁅U,T⁆ * Word.word is A D ∧
      Small r (radius z R) B U ∧
      (∀ i, Small r (radius z R) (C/p) (A i)) ∧
      (∀ i, Small r (radius z R) (C/p) (D i)) := by
  obtain ⟨U,hu,hU⟩ := carrier hl hl' hR hs hr hp.le hq hB hf
  choose A ha hA using fun i => next_carrier hl hl' hR hs hr hp hq hC (hx i)
  choose D hd hD using fun i => next_carrier hl hl' hR hs hr hp hq hC (hy i)
  exact ⟨U,A,D,Shift.bounded ht is (fun j => (hf j).supp) (fun i j => (hx i j).supp)
    (fun i j => (hy i j).supp) step hu ha hd,hU,hA,hD⟩

end Critical.Pack
