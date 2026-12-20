import Orbit.WPickAvg
import Orbit.WExpected
import Orbit.ASignal

/-! Convergence of the scalar observations for arbitrary fixed finite templates. -/
noncomputable section
namespace HTOrbit.WSeq
open Filter MeasureTheory
open scoped Topology

variable {d : Shape} {x : E d} {r δ β a L : ℝ}

theorem gram_close (S : WSeq x r δ β a L) (g h : Maps d) (hg : uniformD g)
    (hh : uniformD h) {C C' : ℝ} {J J' : ℕ} (W V : ℕ → Weight d)
    (hW : ∀ m, Form (S.G m) C J (W m)) (hV : ∀ m, Form (S.G m) C' J' (V m))
    (i j : Fin d.p) :
    Tendsto (fun m => (S.G m).gram (S.z m) i j (g m) (h m) (W m) (V m) -
      ∫ y, (S.G m).meanGram (S.u m) i j (g m) (h m) (W m) (V m) y) atTop (𝓝 0) := by
  refine (S.gram_avg_close g h hg hh W V hW hV i j).congr' ?_
  filter_upwards [S.pick_ctrl hg, S.pick_ctrl hh] with m cg ch
  let : NeZero (S.N m) := ⟨(S.npos m).ne'⟩
  exact congrArg (fun v => (S.G m).gram (S.z m) i j (g m) (h m) (W m) (V m) - v)
    ((S.data m).expGram (S.law m) cg ch (fun k _ => (hW m).cont (S.data m) k)
      (fun k _ => (hV m).cont (S.data m) k) i j)

theorem weak_close (S : WSeq x r δ β a L) (g : Maps d) (hg : uniformD g)
    {C : ℝ} {J : ℕ} (W : ℕ → Weight d) (hW : ∀ m, Form (S.G m) C J (W m))
    (i : Fin d.p) (w : Weight d) (hw : lip w) :
    Tendsto (fun m => (S.G m).weak (S.z m) i (g m) (W m) (w m)) atTop (𝓝 0) := by
  refine (S.weak_avg_close g hg W hW i w hw).congr' ?_
  filter_upwards [S.pick_ctrl hg] with m cg
  let : NeZero (S.N m) := ⟨(S.npos m).ne'⟩
  rw [(S.data m).expWeak (S.law m) cg (fun k _ => (hW m).cont (S.data m) k)
    (hw.continuous m) i, sub_zero]

end HTOrbit.WSeq
