import RapidSplitting
import RapidSmale

/-! It suffices to supply the estimate on one fixed ball. Conjugate
the resulting recipe instead of estimating factorization constants
as the support radius grows. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Assembly HaefligerThurston.Shifts
open HaefligerThurston.Summation
open Filter Metric Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  {J b : ℕ}

lemma Sequences.conjugate {u : ℕ → Diff E} (h : Sequences u) (g : Diff E) :
    Sequences (fun i => g * u i * g⁻¹) :=
  scale_iff.mp (preserved (E:=E) g ⟨tail u,h.mem⟩)

def Choice.compress (P : Choice E 1 J) {g : Diff E}
    (hg : MapsTo (act g) (closedBall (0:E) b) (closedBall 0 1)) :
    Choice E b J where
  list u := onWord (MulAut.conj g).symm.toMonoidHom (P.list (g*u*g⁻¹))
  width u := by rw [length_onWord];exact P.width _
  valid := by
    intro x hx
    filter_upwards [P.valid (hx.conjugate g)] with i hi
    intro hs
    have t : Inside (g * x i * g⁻¹).val ((1:ℕ):ℝ) := by
      rw [Nat.cast_one]
      apply Fixes.inside
      intro p hp
      exact (Inside.fixes (u:=x i) hs).conj g
        (fun a => hp (by simpa only [act,smul_inv_smul] using hg a))
    change val (onWord _ _) = _
    rw [val_map,hi t]
    exact MulEquiv.symm_apply_apply (MulAut.conj g) _
  series := by
    intro x hx k
    obtain ⟨a,c⟩ := P.series (hx.conjugate g) k
    simp only [entry_onWord]
    exact ⟨a.conjugate g⁻¹,c.conjugate g⁻¹⟩

def Choice.localSplitting [FiniteDimensional ℝ E] (P : Choice E 1 J) :
    (scale E).Splitting := by
  have h (b : ℕ) : ∃ g : Diff E, MapsTo (act g) (closedBall (0:E) b) (closedBall 0 1) := by
    obtain ⟨g,hg⟩ := Shifts.compress b (V:=ball (0:E) 1) isOpen_ball
      ⟨0,mem_ball_self zero_lt_one⟩
    exact ⟨g,hg.mono_right ball_subset_closedBall⟩
  choose g hg using h
  exact Choice.splitting (fun b => P.compress (hg b))

theorem one_ball (smale : SmaleDisk) (P : Estimate Plane 1 J)
    (h : Rewrites Plane b)
    (x : groupHomology (Rep.trivial ℤ PlaneGroup ℤ) 2) : x = 0 :=
  disk_vanish smale P.choice.localSplitting h x

end HaefligerThurston.Rapid
