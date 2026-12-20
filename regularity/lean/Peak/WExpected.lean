import Peak.WExpectedPoint
import Peak.WIntegrals

/-! Exchange the finite average over assignments with integration. These equalities
are exact, for arbitrary continuous masks in the active bands. -/

noncomputable section
namespace Peak.GridData
open MeasureTheory

variable {d : Shape} {n : ℕ} [NeZero n] {x : E d} {r β a L C Cg Ch η : ℝ} {G : Grid d n}
  {Ω : Type} [Fintype Ω] [Nonempty Ω] {u : Fin n → Ω → Tone d}
  {g h : D d} {W V : Weight d}

theorem expGram (hG : GridData x r β a L G) (hu : ToneLaw n C η u)
    (hg : ctrl Cg g) (hh : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (W k)) (hV : ∀ k, k < n → Continuous (V k))
    (i j : Fin d.p) :
    avg (fun y : Cell d n → Fin n × Ω => G.gram (sample (Function.uncurry u) y) i j g h W V) =
      ∫ y, G.meanGram u i j g h W V y := by
  let f := fun (y : Cell d n → Fin n × Ω) (v : E d) =>
    dot (G.probe (sample (Function.uncurry u) y) i g W v)
      (G.probe (sample (Function.uncurry u) y) j h V v)
  have hi (y : Cell d n → Fin n × Ω) : Integrable (f y) :=
    hG.probe_dot_integrable
      (z := sample (Function.uncurry u) y) (fun q => hu.valid (y q).1 (y q).2) hg hh hW hV i j
  apply (Peak.W.avg_integral f hi).trans
  exact integral_congr_ae (Filter.Eventually.of_forall (Peak.W.expectedGramPoint G hu i j g h W V))

theorem expFirst (hG : GridData x r β a L G) (hu : ToneLaw n C η u)
    (hg : ctrl Cg g) (hW : ∀ k, k < n → Continuous (W k)) :
    avg (fun y : Cell d n → Fin n × Ω => G.first (sample (Function.uncurry u) y) g W) =
      ∫ y, G.meanFirst u g W y := by
  let f := fun (y : Cell d n → Fin n × Ω) (v : E d) =>
    ∑ q, G.firstCell q (sample (Function.uncurry u) y q) g W v
  have hi (y : Cell d n → Fin n × Ω) : Integrable (f y) :=
    hG.first_integrable
      (z := sample (Function.uncurry u) y) (fun q => hu.valid (y q).1 (y q).2) hg hW
  apply (Peak.W.avg_integral f hi).trans
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v =>
    Peak.W.expectedCellSum (fun q t => G.firstCell q t g W v) u

theorem expSecond (hG : GridData x r β a L G) (hu : ToneLaw n C η u)
    (hg : ctrl Cg g) (hW : ∀ k, k < n → Continuous (W k)) (i : Fin d.p) :
    avg (fun y : Cell d n → Fin n × Ω => G.second (sample (Function.uncurry u) y) i g W) =
      ∫ y, G.meanSecond u i g W y := by
  let f := fun (y : Cell d n → Fin n × Ω) (v : E d) =>
    ∑ q, G.secondCell q (sample (Function.uncurry u) y q) i g W v
  have hi (y : Cell d n → Fin n × Ω) : Integrable (f y) :=
    hG.second_integrable
      (z := sample (Function.uncurry u) y) (fun q => hu.valid (y q).1 (y q).2) hg hW i
  apply (Peak.W.avg_integral f hi).trans
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun v =>
    Peak.W.expectedCellSum (fun q t => G.secondCell q t i g W v) u

end Peak.GridData
