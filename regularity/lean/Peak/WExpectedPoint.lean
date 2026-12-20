import Peak.WAvgs
import Peak.PMarginal
import Peak.PInterface
import Peak.WSInterface

/-! Pointwise mean of the masked Gram test. Two different cells have independent
tones and hence zero mixed mean. A single cell contributes its conditional average. -/

noncomputable section
namespace Peak.W

variable {d : Shape} {n : ℕ} {C η : ℝ} {Ω : Type} [Fintype Ω]
  {u : Fin n → Ω → Tone d}

private lemma exp_probe (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p)
    (g : D d) (W : Weight d) (x : E d) (l : Ind d) :
    G.probe z i g W x l = ∑ q, G.pulse q (z q) i g W x l := by
  unfold Grid.probe Grid.pulse ampT jac
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

private lemma exp_dot (G : Grid d n) (z : Cell d n → Tone d) (i j : Fin d.p)
    (g h : D d) (W V : Weight d) (x : E d) :
    dot (G.probe z i g W x) (G.probe z j h V x) =
    ∑ q, ∑ r, dot (G.pulse q (z q) i g W x) (G.pulse r (z r) j h V x) := by
  unfold dot
  simp only [exp_probe, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private lemma exp_pulse_band (G : Grid d n) (hu : ToneLaw n C η u)
    (q : Cell d n) (i : Fin d.p) (g : D d) (W : Weight d) (x : E d)
    (l : Ind d) (k : Fin n) :
    avg (fun b => G.pulse q (u k b) i g W x l) = 0 := by
  have he := hu.zero k i (g x) (fun θ => ampT (fderiv ℝ (g : E d → E d) x) θ l)
  simp only [Grid.pulse, hu.idx, mul_assoc, avg_scale, he, mul_zero]

private lemma exp_pulse (G : Grid d n) (hu : ToneLaw n C η u)
    (q : Cell d n) (i : Fin d.p) (g : D d) (W : Weight d) (x : E d) (l : Ind d) :
    avg (fun b => G.pulse q (Function.uncurry u b) i g W x l) = 0 := by
  unfold Function.uncurry
  rw [avg_prod (fun k b => G.pulse q (u k b) i g W x l)]
  simp only [exp_pulse_band G hu, avg_zero]

variable [NeZero n] [Nonempty Ω]

/-- Read a function of one designated cell by averaging over the band and tone. -/
private lemma exp_one (q : Cell d n) (F : Tone d → ℝ) (u : Fin n → Ω → Tone d) :
    avg (fun y : Cell d n → Fin n × Ω => F (sample (Function.uncurry u) y q)) =
      avg (fun k => avg (fun b => F (u k b))) := by
  unfold sample
  rw [wave_avg_one q (fun b => F (Function.uncurry u b))]
  exact avg_prod (fun k b => F (u k b))

private lemma exp_distinct (G : Grid d n) (hu : ToneLaw n C η u) (i j : Fin d.p)
    (g h : D d) (W V : Weight d) (x : E d) {q r : Cell d n} (hne : q ≠ r) :
    avg (fun y : Cell d n → Fin n × Ω =>
      dot (G.pulse q (sample (Function.uncurry u) y q) i g W x)
        (G.pulse r (sample (Function.uncurry u) y r) j h V x)) = 0 := by
  unfold dot sample
  rw [avg_sum]
  apply Finset.sum_eq_zero
  intro l _
  rw [wave_avg_mul hne (fun b => G.pulse q (Function.uncurry u b) i g W x l)
    (fun b => G.pulse r (Function.uncurry u b) j h V x l), exp_pulse G hu, zero_mul]

theorem expectedGramPoint (G : Grid d n) (hu : ToneLaw n C η u) (i j : Fin d.p)
    (g h : D d) (W V : Weight d) (x : E d) :
    avg (fun y : Cell d n → Fin n × Ω =>
      dot (G.probe (sample (Function.uncurry u) y) i g W x)
        (G.probe (sample (Function.uncurry u) y) j h V x)) =
      G.meanGram u i j g h W V x := by
  simp only [exp_dot, Grid.meanGram]
  rw [avg_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [avg_sum, Finset.sum_eq_single_of_mem q (Finset.mem_univ _)]
  · exact exp_one q (fun t => dot (G.pulse q t i g W x) (G.pulse q t j h V x)) u
  · exact fun r _ hr => exp_distinct G hu i j g h W V x hr.symm

theorem expectedCellSum (F : Cell d n → Tone d → ℝ) (u : Fin n → Ω → Tone d) :
    avg (fun y : Cell d n → Fin n × Ω => ∑ q, F q (sample (Function.uncurry u) y q)) =
      ∑ q, avg (fun k => avg (fun b => F q (u k b))) := by
  rw [avg_sum]
  exact Finset.sum_congr rfl fun q _ => exp_one q (F q) u

end Peak.W
