import Pair.WAvgs
import Pair.PMarginal
import Pair.PInterface
import Pair.WSInterface

/-! The scalar pulse with a frequency-dependent mask is centered in each band. The mixed average of
two different cells vanishes by independence, leaving one sum over cells. -/
noncomputable section
namespace HTPair.W

variable {d : Shape} {n : ℕ} {C η : ℝ} {Ω : Type} [Fintype Ω]
  {u : Fin n → Ω → Tone d}

private lemma exp_product (G : Grid d n) (z : Cell d n → Tone d) (i j : Fin d.p)
    (g h : D d) (W V : Mask d) (x : E d) :
    G.read z i g W x * G.read z j h V x =
    ∑ q, ∑ r, G.pulse q (z q) i g W x * G.pulse r (z r) j h V x := by
  unfold Grid.read Grid.pulse
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]

private lemma exp_pulse_band (G : Grid d n) (hu : ToneLaw n C η u)
    (q : Cell d n) (i : Fin d.p) (g : D d) (W : Mask d) (x : E d) (k : Fin n) :
    avg (fun b => G.pulse q (u k b) i g W x) = 0 := by
  have he := hu.zero k i (g x) (W k.val x)
  simp only [Grid.pulse, hu.idx, mul_assoc, avg_scale, he, mul_zero]

private lemma exp_pulse (G : Grid d n) (hu : ToneLaw n C η u)
    (q : Cell d n) (i : Fin d.p) (g : D d) (W : Mask d) (x : E d) :
    avg (fun b => G.pulse q (Function.uncurry u b) i g W x) = 0 := by
  unfold Function.uncurry
  rw [avg_prod (fun k b => G.pulse q (u k b) i g W x)]
  simp only [exp_pulse_band G hu, avg_zero]

variable [NeZero n] [Nonempty Ω]

private lemma exp_one (q : Cell d n) (F : Tone d → ℝ) (u : Fin n → Ω → Tone d) :
    avg (fun y : Cell d n → Fin n × Ω => F (sample (Function.uncurry u) y q)) =
      avg (fun k => avg (fun b => F (u k b))) := by
  unfold sample
  rw [wave_avg_one q (fun b => F (Function.uncurry u b))]
  exact avg_prod (fun k b => F (u k b))

private lemma exp_distinct (G : Grid d n) (hu : ToneLaw n C η u) (i j : Fin d.p)
    (g h : D d) (W V : Mask d) (x : E d) {q r : Cell d n} (hne : q ≠ r) :
    avg (fun y : Cell d n → Fin n × Ω =>
      G.pulse q (sample (Function.uncurry u) y q) i g W x *
        G.pulse r (sample (Function.uncurry u) y r) j h V x) = 0 := by
  unfold sample
  rw [wave_avg_mul hne (fun b => G.pulse q (Function.uncurry u b) i g W x)
    (fun b => G.pulse r (Function.uncurry u b) j h V x), exp_pulse G hu, zero_mul]

theorem expectedGramPoint (G : Grid d n) (hu : ToneLaw n C η u) (i j : Fin d.p)
    (g h : D d) (W V : Mask d) (x : E d) :
    avg (fun y : Cell d n → Fin n × Ω =>
      G.read (sample (Function.uncurry u) y) i g W x *
        G.read (sample (Function.uncurry u) y) j h V x) =
      G.meanGram u i j g h W V x := by
  simp only [exp_product, Grid.meanGram]
  rw [avg_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [avg_sum, Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · exact exp_one q (fun t => G.pulse q t i g W x * G.pulse q t j h V x) u
  · exact fun r _ hr => exp_distinct G hu i j g h W V x hr.symm

theorem expectedWeakPoint (G : Grid d n) (hu : ToneLaw n C η u) (i : Fin d.p)
    (g : D d) (W : Mask d) (w : Scalar d) (x : E d) :
    avg (fun y : Cell d n → Fin n × Ω =>
      w x * G.read (sample (Function.uncurry u) y) i g W x) = 0 := by
  rw [avg_scale]
  change w x * avg (fun y : Cell d n → Fin n × Ω =>
    ∑ q, G.pulse q (sample (Function.uncurry u) y q) i g W x) = 0
  rw [avg_sum]
  suffices (∑ q, avg (fun y : Cell d n → Fin n × Ω =>
      G.pulse q (sample (Function.uncurry u) y q) i g W x)) = 0 by rw [this, mul_zero]
  refine Finset.sum_eq_zero fun q _ => ?_
  rw [exp_one q (fun t => G.pulse q t i g W x) u]
  simp only [exp_pulse_band G hu, avg_zero]

end HTPair.W
