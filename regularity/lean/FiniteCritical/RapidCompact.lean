import FiniteCritical.RapidChart
import Mathlib.Analysis.Normed.Group.Bounded

/-! Bounds for each fixed compactly supported diffeomorphism.
No uniform bounds for arbitrary families are presumed. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open Filter Metric Topology
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {u : Diff E} {n : ℕ} {r : ℝ}

lemma Inside.fixes (h : Inside u.val r) : Fixes (closedBall (0:E) r) u := by
  intro p hp
  apply h
  simpa [mem_closedBall] using hp

lemma Fixes.inside (h : Fixes (closedBall (0:E) r) u) : Inside u.val r := by
  intro p hp
  apply h
  simpa [mem_closedBall] using hp

lemma Size.one (n : ℕ) : Size (move (1 : Diff E)) n 0 := by
  intro x
  exact vanished (Eventually.of_forall (fun y => by
    change (1:Diff E) • y - y = 0
    simp)) _

lemma Size.nonneg {f : E → E} (h : Size f n r) : 0 ≤ r := (h 0).nonneg

lemma Size.mono {f : E → E} {s : ℝ} {m : ℕ} (h : Size f n r) (le : m ≤ n) (h' : r ≤ s) :
    Size f m s := fun x => (h x).mono le h'

lemma Size.action (h : Size (move u) (n+1) r) :
    Size (fderiv ℝ (act u)) n (r+1) := by
  intro x i hi
  rw [norm_iteratedFDeriv_fderiv, move_plus,
    iteratedFDeriv_add ((smooth_move _).of_le (by simp)) contDiff_id,Pi.add_apply]
  exact (norm_add_le _ _).trans
    (add_le_add (h x _ (Nat.succ_le_succ hi)) (id_bound _ (by omega) _))

variable [ProperSpace E]
theorem bounded (u : Diff E) (n : ℕ) : ∃ A, Size (move u) n A := by
  obtain ⟨s,hs⟩ := support u
  have cap (i : ℕ) : ∃ c, ∀ p ∈ closedBall (0:E) s, ‖iteratedFDeriv ℝ i (move u) p‖ ≤ c :=
    (isCompact_closedBall _ _).exists_bound_of_continuousOn
      ((smooth_move u).continuous_iteratedFDeriv (m:=i) (by simp)).continuousOn
  choose c hc using cap
  obtain ⟨b,hb⟩ := ((Set.finite_Iic n).image c).exists_le
  refine ⟨max 0 b,fun x => ?_⟩
  by_cases h : x ∈ closedBall (0:E) s
  · intro i hi
    exact (hc _ _ h).trans ((hb _ ⟨i,hi,rfl⟩).trans (le_max_right _ _))
  · exact (Fixes.off (n:=n) isClosed_closedBall (Inside.fixes (u:=u) hs) h).mono le_rfl (le_max_left _ _)

theorem bounded_action (g : Diff E) (n : ℕ) :
    ∃ A, 0 ≤ A ∧ Size (fderiv ℝ (act g)) n A := by
  obtain ⟨b,h⟩ := bounded g (n+1)
  exact ⟨b+1,add_nonneg h.nonneg zero_le_one,h.action⟩

end FiniteOrderTools.Rapid
