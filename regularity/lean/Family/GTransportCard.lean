import Family.GBase
import Family.MCard

/-! # Cardinal bounds for the two transport models in every even codimension -/
noncomputable section
namespace HTFamily.G
open Cardinal

/-- Evaluation on the parameter simplex times the spatial space determines a plot. -/
theorem plots_card (d : ℕ) [NeZero d] (k : ℕ) : #(P d k) ≤ #(ℕ → Bool) := by
  let _ := reg d
  let : Nonempty (FiniteTransport.Δ k) := ⟨vert 0⟩
  apply HTFamily.M.continuous_card (d := d)
    (fun p : P d k => fun x : FiniteTransport.Δ k × E d => p.val x.1 x.2)
    (fun p => p.regular.jets.value)
  intro p q h
  exact Critical.Component.Plot.ext fun t => Equiv.ext fun x => congrFun h (t,x)

/-- A transport is recovered from its family based at vertex zero. -/
theorem joint_card (d : ℕ) [NeZero d] (k : ℕ) : #(J d k) ≤ #(ℕ → Bool) := by
  let _ := reg d
  refine le_trans (mk_le_of_injective (f := @forget d k) ?_) (plots_card d k)
  intro p q h
  apply Subtype.ext
  have eq := congrArg (fun u : P d k => FiniteTransport.ofFamily u.val) h
  exact (p.property.recover (vert 0)).symm.trans (eq.trans (q.property.recover (vert 0)))

end HTFamily.G
