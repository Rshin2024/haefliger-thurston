import Pair.WApproxBase
import Pair.WRead
import Pair.PFormLaws
import Pair.ASignal

/-! The scalar weak and Gram estimates for finite templates pass to every
uniformly approximable profile. Only the original profiles need global
bounds, since all errors are integrated over the first actor's fixed ball. -/

noncomputable section
namespace HTPair
open MeasureTheory Metric Filter
open scoped Topology

variable {d : Shape} {x : E d} {r β a L : ℝ} {N : ℕ → ℕ}
    {G : ∀ m, Grid d (N m)} {z : ∀ m, Cell d (N m) → Tone d}
    {g h : Maps d} {W V : ℕ → Mask d} {w : Weight d}

theorem approx_weak (hG : ∀ m, GridData x r β a L (G m))
    (hz : ∀ m q, Valid (N m) (z m q)) (i : Fin d.p)
    (hg : uniformD g) (hW : Approximable N G W) (hw : lip w)
    (ht : ∀ C J (V : ℕ → Mask d), (∀ m, Form (G m) C J (V m)) →
      Tendsto (fun m => (G m).weak (z m) i (g m) (V m) (w m)) atTop (𝓝 0)) :
    Tendsto (fun m => (G m).weak (z m) i (g m) (W m) (w m)) atTop (𝓝 0) := by
  obtain ⟨R,hR,ho⟩ := hg.read_support x r
  obtain ⟨Cg,_,cg⟩ := hg
  have hc := hw.continuous
  obtain ⟨A,hA,hwB,_⟩ := hw
  have ha := zero_le_one.trans hA
  refine WApprox.tendsto_zero (K := A * |a| * volume.real (closedBall (0:E d) R))
    (mul_nonneg (mul_nonneg ha (abs_nonneg _)) measureReal_nonneg) _ ?_
  intro ε he _
  obtain ⟨C,J,V,_,hV,hd⟩ := hW.approx R ε hR he
  refine ⟨_,ht C J V hV,?_⟩
  intro m
  have cv (k) (_ : k < N m) : Continuous (Function.uncurry (V m k)) := (hV m).cont (hG m) k
  refine WApprox.integral_diff ((hG m).weak_integrable (hz m) (cg m) (hW.cont m) (hc m) i)
    ((hG m).weak_integrable (hz m) (cg m) cv (hc m) i) ?_ ?_
  · intro y hy
    simp only [(hG m).read_out _ _ _ _ y (ho m y hy)]
  · intro y hy
    rw [← mul_sub, abs_mul, mul_assoc A]
    exact mul_le_mul (hwB m y) ((hG m).read_sub (hz m) i (g m) y he.le
      (fun k hk => hd m k hk y hy)) (abs_nonneg _) ha

theorem approx_gram (hG : ∀ m, GridData x r β a L (G m))
    (hz : ∀ m q, Valid (N m) (z m q)) (i j : Fin d.p)
    (hg : uniformD g) (hh : uniformD h) (hW : Approximable N G W) (hV : Approximable N G V)
    (ht : ∀ C C' J J' (W' V' : ℕ → Mask d),
      (∀ m, Form (G m) C J (W' m)) → (∀ m, Form (G m) C' J' (V' m)) →
      Tendsto (fun m => (G m).gram (z m) i j (g m) (h m) (W' m) (V' m) -
        (G m).target i j (g m) (h m) (W' m) (V' m)) atTop (𝓝 0)) :
    Tendsto (fun m => (G m).gram (z m) i j (g m) (h m) (W m) (V m) -
      (G m).target i j (g m) (h m) (W m) (V m)) atTop (𝓝 0) := by
  obtain ⟨R,hR,ho⟩ := hg.read_support x r
  obtain ⟨Cg,_,cg⟩ := hg
  obtain ⟨Ch,_,ch⟩ := hh
  obtain ⟨B,hB,hb⟩ := hW.bound
  obtain ⟨D,hD,hd⟩ := hV.bound
  have hB₀ := zero_le_one.trans hB
  have hD₀ := zero_le_one.trans hD
  let K := a^2 * (B+D+1) * volume.real (closedBall (0:E d) R)
  have hK : 0 ≤ K := mul_nonneg (by positivity) measureReal_nonneg
  refine WApprox.tendsto_zero (add_nonneg hK hK) _ ?_
  intro ε he he'
  obtain ⟨C,J,W',_,fw,ew⟩ := hW.approx R ε hR he
  obtain ⟨C',J',V',_,fv,ev⟩ := hV.approx R ε hR he
  refine ⟨_,ht C C' J J' W' V' fw fv,?_⟩
  intro m
  have cw (k) (_ : k < N m) : Continuous (Function.uncurry (W' m k)) := (fw m).cont (hG m) k
  have cv (k) (_ : k < N m) : Continuous (Function.uncurry (V' m k)) := (fv m).cont (hG m) k
  have ep : |(G m).gram (z m) i j (g m) (h m) (W m) (V m) -
      (G m).gram (z m) i j (g m) (h m) (W' m) (V' m)| ≤ K * ε := by
    refine WApprox.integral_diff ((hG m).read_mul_integrable (hz m) (cg m) (ch m)
      (hW.cont m) (hV.cont m) i j)
      ((hG m).read_mul_integrable (hz m) (cg m) (ch m) cw cv i j) ?_ ?_
    · intro y hy
      simp only [(hG m).read_out _ _ _ _ y (ho m y hy), zero_mul]
    · intro y hy
      have hu := (hG m).read_bound (hz m) i (g m) (W := W m) y hB₀ (fun k hk => hb m k hk y)
      have hv := (hG m).read_bound (hz m) j (h m) (W := V m) y hD₀ (fun k hk => hd m k hk y)
      have hu' := (hG m).read_sub (hz m) i (g m) (W := W m) (V := W' m) y he.le
        (fun k hk => ew m k hk y hy)
      have hv' := (hG m).read_sub (hz m) j (h m) (W := V m) (V := V' m) y he.le
        (fun k hk => ev m k hk y hy)
      simpa only [sq_abs] using WApprox.prod_diff (abs_nonneg a) hB₀ he.le he' hu hv hu' hv'
  have et : |(G m).target i j (g m) (h m) (W m) (V m) -
      (G m).target i j (g m) (h m) (W' m) (V' m)| ≤ K * ε := by
    rw [(hG m).target_integral (cg m) (ch m) (hW.cont m) (hV.cont m),
      (hG m).target_integral (cg m) (ch m) cw cv]
    refine WApprox.integral_diff ((hG m).pointTarget_integrable (cg m) (ch m)
      (hW.cont m) (hV.cont m) i j)
      ((hG m).pointTarget_integrable (cg m) (ch m) cw cv i j) ?_ ?_
    · intro y hy
      simp only [WApprox.target_off (hG m) _ _ _ _ _ _ y (ho m y hy)]
    · intro y hy
      exact WApprox.target_diff (hG m) i j (g m) (h m) y hB₀ hD₀ he.le he'
        (hW.cont m) (hV.cont m) cw cv
        (fun k hk => hb m k hk y) (fun k hk => hd m k hk y)
        (fun k hk => ew m k hk y hy) (fun k hk => ev m k hk y hy)
  rw [sub_sub_sub_comm, add_mul]
  exact (abs_sub _ _).trans (add_le_add ep et)

end HTPair
