import Pair.WSeq
import Pair.WIntegrals
import Pair.WRead

/-! Uniform control of readings with a frequency-dependent profile. -/

noncomputable section
namespace HTPair

variable {d : Shape} {x : E d} {r δ β a L : ℝ}

theorem WSeq.read_signal (S : WSeq x r δ β a L) (i : Fin d.p)
    (g : Maps d) (W : ℕ → Mask d) (hg : uniformD g) (hw : Approximable S.N S.G W) :
    signal (fun m => (S.G m).read (S.z m) i (g m) (W m)) := by
  obtain ⟨R,_,hR⟩ := hg.read_support x r
  obtain ⟨B,hB,hbound⟩ := hw.bound
  obtain ⟨_,_,hc⟩ := hg
  refine ⟨fun m => (S.data m).read_continuous (S.valid m) (hc m) (hw.cont m) i,
    max 1 (max R (|a| * B)),le_max_left ..,?_,?_⟩
  · intro m y
    exact ((S.data m).read_bound (S.valid m) i (g m) y (zero_le_one.trans hB)
      (fun k hk => hbound m k hk y)).trans ((le_max_right ..).trans (le_max_right ..))
  · intro m y hy
    exact (S.data m).read_out _ _ _ _ y (hR _ _ (lt_of_le_of_lt
      ((le_max_left ..).trans (le_max_right ..)) hy))

end HTPair
