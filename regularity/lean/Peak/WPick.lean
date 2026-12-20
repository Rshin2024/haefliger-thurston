import Peak.WPickAvg
import Peak.WExpected
import Peak.RMassGood

/-! Replace the finite assignment means by the integrals of the single-cell means. -/
noncomputable section
namespace Peak.WSeq
open Filter MeasureTheory
open scoped Topology

variable {d : Shape} {x : E d} {r δ β a L : ℝ}

theorem gram_close (S : WSeq x r δ β a L) (g h : Maps d) (hg : uniformD g)
    (hh : uniformD h) {C : ℝ} {J : ℕ} (W V : ℕ → Weight d)
    (hW : ∀ m, Form (S.G m) C J (W m)) (hV : ∀ m, Form (S.G m) C J (V m))
    (hw : Slow S.N W) (hv : Slow S.N V) (i j : Fin d.p) :
    Tendsto (fun m => (S.G m).gram (S.z m) i j (g m) (h m) (W m) (V m) -
      ∫ y, (S.G m).meanGram (S.u m) i j (g m) (h m) (W m) (V m) y) atTop (𝓝 0) := by
  refine (S.gram_avg_close g h hg hh W V hW hV i j).congr' ?_
  filter_upwards [S.pick_ctrl hg, S.pick_ctrl hh] with m cg ch
  let : NeZero (S.N m) := ⟨(S.npos m).ne'⟩
  exact congrArg (fun v => (S.G m).gram (S.z m) i j (g m) (h m) (W m) (V m) - v)
    ((S.data m).expGram (S.law m) cg ch (r_slow_cont hw m) (r_slow_cont hv m) i j)

theorem first_close (S : WSeq x r δ β a L) (g : Maps d) (hg : uniformD g)
    {C : ℝ} {J : ℕ} (W : ℕ → Weight d) (hW : ∀ m, Form (S.G m) C J (W m))
    (hw : Slow S.N W) :
    Tendsto (fun m => (S.G m).first (S.z m) (g m) (W m) -
      ∫ y, (S.G m).meanFirst (S.u m) (g m) (W m) y) atTop (𝓝 0) := by
  refine (S.first_avg_close g hg W hW).congr' ?_
  filter_upwards [S.pick_ctrl hg] with m cg
  let : NeZero (S.N m) := ⟨(S.npos m).ne'⟩
  exact congrArg (fun v => (S.G m).first (S.z m) (g m) (W m) - v)
    ((S.data m).expFirst (S.law m) cg (r_slow_cont hw m))

theorem second_close (S : WSeq x r δ β a L) (g : Maps d) (hg : uniformD g)
    {C : ℝ} {J : ℕ} (W : ℕ → Weight d) (hW : ∀ m, Form (S.G m) C J (W m))
    (hw : Slow S.N W) (i : Fin d.p) :
    Tendsto (fun m => (S.G m).second (S.z m) i (g m) (W m) -
      ∫ y, (S.G m).meanSecond (S.u m) i (g m) (W m) y) atTop (𝓝 0) := by
  refine (S.second_avg_close g hg W hW i).congr' ?_
  filter_upwards [S.pick_ctrl hg] with m cg
  let : NeZero (S.N m) := ⟨(S.npos m).ne'⟩
  exact congrArg (fun v => (S.G m).second (S.z m) i (g m) (W m) - v)
    ((S.data m).expSecond (S.law m) cg (r_slow_cont hw m) i)

/-- The two masks can use different fixed bounds and template lengths. -/
theorem gram_close_mixed (S : WSeq x r δ β a L) (g h : Maps d) (hg : uniformD g)
    (hh : uniformD h) {C C' : ℝ} {J J' : ℕ} (W V : ℕ → Weight d)
    (hW : ∀ m, Form (S.G m) C J (W m)) (hV : ∀ m, Form (S.G m) C' J' (V m))
    (hw : Slow S.N W) (hv : Slow S.N V) (i j : Fin d.p) :
    Tendsto (fun m => (S.G m).gram (S.z m) i j (g m) (h m) (W m) (V m) -
      ∫ y, (S.G m).meanGram (S.u m) i j (g m) (h m) (W m) (V m) y) atTop (𝓝 0) :=
  S.gram_close g h hg hh (C := max C C') (J := max J J') W V
    (fun m => (hW m).mono (le_max_left ..) (le_max_left ..))
    (fun m => (hV m).mono (le_max_right ..) (le_max_right ..)) hw hv i j

end Peak.WSeq
