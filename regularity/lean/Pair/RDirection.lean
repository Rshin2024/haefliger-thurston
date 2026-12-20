import Pair.Frequency

/-! The tensor direction at the frequency of a sampled cell. -/
noncomputable section
namespace HTPair.R

def direction (d : Shape) (Y : Type) [TopologicalSpace Y] (j : Ind d) :
    C(Y × Freq d,ℝ) where
  toFun x := power (unit d x.2) j
  continuous_toFun := by
    have hq : Continuous (fun x : Y × Freq d => x.2.val) :=
      continuous_subtype_val.comp continuous_snd
    have hn : ∀ x : Y × Freq d, ‖x.2.val‖ ≠ 0 :=
      fun x => (zero_lt_one.trans_le (norm_freq x.2).1).ne'
    have hu : Continuous (fun x : Y × Freq d => unit d x.2) :=
      (hq.norm.inv₀ hn).smul hq
    exact continuous_finsetProd _ fun l _ =>
      (PiLp.continuous_apply 2 (fun _ : I d => ℝ) (j l)).comp hu

end HTPair.R
