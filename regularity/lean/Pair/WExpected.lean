import Pair.WExpectedPoint
import Pair.WIntegrals

/-! Exact expectations of the scalar Gram test and the weak integral,
after integration over the spatial variable. -/

noncomputable section
namespace HTPair.GridData
open MeasureTheory

variable {d : Shape} {n : ℕ} [NeZero n] {x : E d} {r β a L C Cg Ch η : ℝ} {G : Grid d n}
  {Ω : Type} [Fintype Ω] [Nonempty Ω] {u : Fin n → Ω → Tone d}
  {g h : D d} {W V : Mask d} {w : Scalar d}

theorem expGram (hG : GridData x r β a L G) (hu : ToneLaw n C η u)
    (hg : ctrl Cg g) (hh : ctrl Ch h)
    (hW : ∀ k, k < n → Continuous (Function.uncurry (W k)))
    (hV : ∀ k, k < n → Continuous (Function.uncurry (V k)))
    (i j : Fin d.p) :
    avg (fun y : Cell d n → Fin n × Ω => G.gram (sample (Function.uncurry u) y) i j g h W V) =
      ∫ y, G.meanGram u i j g h W V y := by
  let f := fun (y : Cell d n → Fin n × Ω) (v : E d) =>
    G.read (sample (Function.uncurry u) y) i g W v *
      G.read (sample (Function.uncurry u) y) j h V v
  have hi (y : Cell d n → Fin n × Ω) : Integrable (f y) :=
    hG.read_mul_integrable
      (z := sample (Function.uncurry u) y) (fun q => hu.valid (y q).1 (y q).2) hg hh hW hV i j
  apply (HTPair.W.avg_integral f hi).trans
  exact integral_congr_ae
    (Filter.Eventually.of_forall (HTPair.W.expectedGramPoint G hu i j g h W V))

theorem expWeak (hG : GridData x r β a L G) (hu : ToneLaw n C η u)
    (hg : ctrl Cg g) (hW : ∀ k, k < n → Continuous (Function.uncurry (W k)))
    (hw : Continuous w) (i : Fin d.p) :
    avg (fun y : Cell d n → Fin n × Ω => G.weak (sample (Function.uncurry u) y) i g W w) = 0 := by
  let f := fun (y : Cell d n → Fin n × Ω) (v : E d) =>
    w v * G.read (sample (Function.uncurry u) y) i g W v
  have hi (y : Cell d n → Fin n × Ω) : Integrable (f y) :=
    hG.weak_integrable
      (z := sample (Function.uncurry u) y) (fun q => hu.valid (y q).1 (y q).2) hg hW hw i
  apply (HTPair.W.avg_integral f hi).trans
  have he (v : E d) : avg (fun y => f y v) = 0 := HTPair.W.expectedWeakPoint G hu i g W w v
  simp only [he, integral_zero]

end HTPair.GridData
