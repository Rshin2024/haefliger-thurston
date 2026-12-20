import Range.CShrinkMovie
import Range.CScale

/-! # Support normalization of a finite marked cycle -/

noncomputable section
namespace HTRange.C
open FiniteTransport Critical.Component Critical.Shift Metric
open FiniteOrderTools Strip
open scoped unitInterval

variable {n r k : ℕ} {M : Marks}

namespace Shrink

private def inside (R : ℝ) (x : XObj n r Set.univ k) : Prop :=
  ∀ s, Supported (closedBall (0 : E n) R) (x.val.val s)

private theorem together (z : Finset (YObj n r M Set.univ k)) :
    ∃ R : ℝ, 0 < R ∧ ∀ x ∈ z, inside R x.base ∧ ∀ i l, inside R (x.entry i l) := by
  let J := ↥z × Option (Σ i : M.B, Fin (M.len i))
  let label (j : J) : XObj n r Set.univ k :=
    match j.2 with
    | none => j.1.val.base
    | some p => j.1.val.entry p.1 p.2
  have hs (j : J) : ∃ R, inside R (label j) := (label j).val.regular.support
  choose R hR using hs
  obtain ⟨B,hB⟩ := (Set.finite_range R).bddAbove
  have h (j : J) : inside (max B 1) (label j) := by
    intro s
    exact (hR j s).mono (closedBall_subset_closedBall
      ((hB (Set.mem_range_self j)).trans (le_max_left _ _)))
  refine ⟨max B 1,zero_lt_one.trans_le (le_max_right _ _),?_⟩
  intro x hx
  exact ⟨h (⟨x,hx⟩,none),fun i l => h (⟨x,hx⟩,some ⟨i,l⟩)⟩

private theorem unitX_end {R : ℝ} {a : Paths (E n) r}
    (ha : Set.MapsTo (a.val 1) (closedBall 0 R) (closedBall 0 1))
    {x : XObj n r Set.univ k} (hx : inside R x) :
    UnitX (moveX a x (fun _ => true)) := by
  intro s y hy
  have h : (a.val 1)⁻¹ y ∉ closedBall (0 : E n) R := by
    intro he
    have hin := ha he
    rw [show a.val 1 ((a.val 1)⁻¹ y) = y from (a.val 1).apply_symm_apply y] at hin
    exact hy hin
  rw [moveX_end, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hx s _ h]
  exact (a.val 1).apply_symm_apply y

private theorem unitY_end {R : ℝ} {a : Paths (E n) r}
    (ha : Set.MapsTo (a.val 1) (closedBall 0 R) (closedBall 0 1))
    {x : YObj n r M Set.univ k} (hx : inside R x.base ∧ ∀ i l, inside R (x.entry i l)) :
    UnitY ((movie a M).endpoint true x) := by
  have e : (movie a M).endpoint true x = moveY a x (fun _ => true) :=
    Movie.endpoint_ofMap (panels a M) x true
  exact e.symm ▸ (show UnitY (moveY a x (fun _ => true)) from
    ⟨unitX_end ha hx.1,fun i l => unitX_end ha (hx.2 i l)⟩)

private theorem send_start (a : Paths (E n) r) (z : (strip (Y n r M Set.univ)).Ch k) :
    (movie a M).send false k z = z := by
  apply Obj.on_support _ LinearMap.id z
  intro x _
  rw [Movie.send_gen, LinearMap.id_apply]
  exact congrArg (strip (Y n r M Set.univ)).gen (movie_start a x)

end Shrink

/-- Simultaneously conjugate the base and all marked plots into the unit ball.
The signed prism witnesses equality of the two cycle classes. -/
theorem shrink (z : (Y n r M Set.univ).C (k+1)) (hz : (Y n r M Set.univ).bd k z = 0) :
    ∃ z' : (Y n r M Set.univ).C (k+1), (∀ x ∈ z'.support, UnitY x) ∧
      ∃ w, (Y n r M Set.univ).bd (k+1) w = z' - z := by
  obtain ⟨R,hR,h⟩ := Shrink.together (M := M) (n := n) (r := r) (k := k+1) z.support
  obtain ⟨a,ha⟩ := scale_path n r R hR
  obtain ⟨w,hw⟩ := (Shrink.movie a M).cycle (k := k) z (fun _ _ => trivial) hz
  rw [Shrink.send_start (k := k+1) (M := M) a z] at hw
  refine ⟨(Shrink.movie a M).send true (k+1) z,?_,w,hw⟩
  intro x hx
  obtain ⟨y,hy,he⟩ := Box.Fold.send_mem (Shrink.movie a M) true z x hx
  subst x
  exact Shrink.unitY_end ha (h y hy)

end HTRange.C
