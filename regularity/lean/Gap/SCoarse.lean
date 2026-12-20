import Gap.SCoarseAux
import Gap.SFubini
import Gap.SSublevel

/-! Uniform trivial and coarse estimates for a single scalar Haar trace. -/
namespace Gap.S

variable {N X : ℝ} {A : Mat ℝ}

/-- Bound the trace using the full support interval of length twelve. -/
theorem trc_trivial (hn : 1 ≤ N) (hX : 1 ≤ X) (hd : A.det = 1) (hb : A.Bound X) :
    |trc N A| ≤ 84 * X * N :=
  trc_trivial_of_support hn (trc_eq hn hX hd hb) (traceAt_bound hn hX hd hb)
    (fun _ hx => traceAt_support hn hX hd hb hx)

/-- When the diagonal entries differ, the sublevel estimate gains a square root. -/
theorem trc_coarse (hn : 1 ≤ N) (hX : 1 ≤ X) (hd : A.det = 1) (hb : A.Bound X)
    (hne : A.a ≠ A.d) :
    |trc N A| ≤ 4096 * X^2 * Real.sqrt N / Real.sqrt |A.a - A.d| :=
  trc_coarse_of_support hn hX hne (trc_eq hn hX hd hb) (traceAt_bound hn hX hd hb)
    (fun _ hx => traceAt_support hn hX hd hb hx) (region_measure hn hX hne)

end Gap.S
