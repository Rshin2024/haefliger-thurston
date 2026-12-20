import Peak.QMean

/-! An estimate on one cell, uniform in the band and sample index. -/
noncomputable section
namespace Peak.Q
open Metric MeasureTheory Filter
open scoped Topology
variable {d : Shape} {n : ℕ}


variable {x : E d} {r β a L C M B τ : ℝ} {G : Grid d n} {g h : D d} {W : Weight d}

lemma single (hG : GridData x r β a L G) (hg : ctrl C g) (hh : ctrl C h)
    (hb : OneBound d C a L M) (hm : 0 ≤ M)
    (hw : ∀ k y, |W k y| ≤ 1)
    (hl : ∀ k, k < n → ∀ y z, |W k y - W k z| ≤ band n k * dist y z)
    (hc : Close n B g h W) (hτ : ∀ k, B*n ≤ band n k * τ)
    (q : Cell d n) (i : Fin d.p) (y : E d) {t : Tone d} (ht : Valid n t) :
    |sqdiff (G.pulse q t i g W y) (G.pulse q t i h W y)| ≤ M *
      (cost n B (band n t.band * dist (g y) (h y)) + pay g h τ y) := by
  by_cases z : W t.band (g y) ≠ 0 ∨ W t.band (h y) ≠ 0
  · have hz := hc y t.band ht.idx z
    have h' := le_of_mul_le_mul_left (hz.trans (hτ _)) (band_pos n t.band)
    rw [cost, ite_eq_left hz, pay, ite_eq_left h']
    exact hb hG hg hh ht (hw t.band) (hl t.band ht.idx) q i y
  · push Not at z
    have hu := cost_nonneg n B (mul_nonneg (band_pos n t.band).le (dist_nonneg (x:=g y) (y:=h y)))
    simpa [sqdiff,Grid.pulse,z.1,z.2,dot] using
      mul_nonneg hm (add_nonneg hu (pay_nonneg g h τ y))

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {u : Fin n → Ω → Tone d} {K η : ℝ}

lemma per_cell (hG : GridData x r β a L G) (hg : ctrl C g) (hh : ctrl C h)
    (hb : OneBound d C a L M) (hm : 0 ≤ M)
    (hw : ∀ k y, |W k y| ≤ 1)
    (hl : ∀ k, k < n → ∀ y z, |W k y - W k z| ≤ band n k * dist y z)
    (hc : Close n B g h W) (hτ : ∀ k, B*n ≤ band n k * τ)
    (hn : 0 < n) (hB : 0 ≤ B) (hu : ToneLaw n K η u)
    (q : Cell d n) (i : Fin d.p) (y : E d) :
    |localDiff G u i g h W y q| ≤ M*(rate B n + pay g h τ y) := by
  unfold localDiff
  apply avg_cap (z := dist (g y) (h y)) hn hB dist_nonneg hm
  intro k
  apply abs_average
  intro b
  have e := single hG hg hh hb hm hw hl hc hτ q i y (hu.valid k b)
  rw [hu.idx k b] at e
  exact e

end Peak.Q
