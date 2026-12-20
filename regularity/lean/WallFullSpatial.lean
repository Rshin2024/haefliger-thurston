import WallRealRate

/-! Spatial, signed, and higher derivative estimates for the actual
one-step contraction on all chains, without any cycle hypothesis. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}

open AffinePlot.Sheets
variable {G : Type} [Monoid G] {l q : ℕ}

variable [Nonempty ι]

namespace StageData
variable (U : StageData ι H N) (π : Projection ι G) (s : Schedule ι H N)

theorem spatial_h (R : Set G) (h : H.val ≤ M) (e : l < p)
    {z : U.index →₀ Normal G} (g : Terms (s.RawItem π R (U.labels s p) k l) m z)
    (a : Upgrade.Raw s π R q)
    (clock : s.t*s.R^Upgrade.power ι N (k+homCost ι N p) q ≤ 1) :
    Terms (s.Spatial π R (U.labels s p) (k+homCost ι N p) (l+1) q)
      (m * allowance M (k+homCost ι N p)) ((U.actualCon π s.t).H z) := by
  have c := Upgrade.affordable (s:=s) clock
  exact (U.signed_h π s R h e g).relax (fun _ v => s.spatial π R clock a
    (s.controlled π R (s.live_mono (Nat.le_succ _) c) (s.resolve π R c v)))

open Start

theorem entered_h (S : Set (Lifts ι)) (h : H.val ≤ M) (e : l < p)
    {z : U.index →₀ Normal G} (g : Terms (Input s π S (U.labels (prepare s) p) k l) m z)
    (a : ∀ f ∈ S, Initial s q f)
    (clock : s.t*s.R^(power ι N * Upgrade.power ι N (k+1+homCost ι N p) q) ≤ 1) :
    Terms ((prepare s).Spatial π (π.ρ '' S) (U.labels (prepare s) p) (k+1+homCost ι N p) (l+1) q)
      (m * allowance M (k+1+homCost ι N p)) ((U.actualCon π s.t).H z) := by
  rw [pow_mul] at clock
  have t : (prepare s).t * (prepare s).R^Upgrade.power ι N (k+1+homCost ι N p) q ≤ 1 := clock
  have c := (prepare s).live_mono (Nat.zero_le _) (Upgrade.affordable (s:=prepare s) t)
  exact U.spatial_h π (prepare s) _ h e
    (g.relax (fun _ => input_raw s π S a c)) (raw s π S a) t

end StageData
end HaefligerThurston.Fourier.Center
