import Orbit.WSeq
import Mathlib.Analysis.SpecificLimits.Basic

/-! A diagonal choice of grids, tone laws and probe tests, stable under reindexing. -/

noncomputable section
namespace HTOrbit.WSeq
open Filter
open scoped Topology

variable {d : Shape} {x : E d} {r δ β a L : ℝ}

/-- All data for one observation level, including the realized permutations. -/
private structure Window (x : E d) (r δ β a L : ℝ) (m : ℕ) where
  N : ℕ
  large : m+1 ≤ N
  G : Grid d N
  grid : GridOK x r δ β ((m:ℝ)+1)⁻¹ a L G
  Ω : Type
  fin : Fintype Ω
  ne : Nonempty Ω
  u : Fin N → Ω → Tone d
  law : @ToneLaw d Ω fin N ((m:ℝ)+1) ((m:ℝ)+1)⁻¹ u
  z : Cell d N → Tone d
  valid : ∀ i, Valid N (z i)
  close : ∀ q, ‖(z q).θ - basis (z q).color‖ ≤ ((m:ℝ)+1)⁻¹
  pick : letI := fin
    ∀ (p : ProbeCfg G ((m:ℝ)+1) (m+1)) (k : ObsKind d),
      |obs p k z - avg (fun y => obs p k (sample (Function.uncurry u) y))| ≤ ((m:ℝ)+1)⁻¹
  f : Fin d.p → D d
  fits : Fits x r δ f
  ctrl_f : ∀ i, ctrl L (f i)
  approx : ∀ i y, ‖form (f i) y - G.tensor z i 1 y‖ ≤ ((m:ℝ)+1)⁻¹

private theorem window_exists (hT : ToneExists d) (hs : Selection d)
    (hr : 0 < r) (hβ : 0 < β) (ha : 0 < a) (hL : 1 ≤ L)
    (grids : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∃ G : Grid d n, GridOK x r δ β ε a L G) (m : ℕ) :
    Nonempty (Window x r δ β a L m) := by
  let C : ℝ := (m:ℝ)+1
  have hc : 1 ≤ C := le_add_of_nonneg_left (Nat.cast_nonneg m)
  have he : 0 < C⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hc)
  have sel := hs x r β a L C (m+1) C⁻¹ hr hβ ha hL hc he
  obtain ⟨n, hmn, ⟨G, hG⟩, ⟨Ω, fi, ne, u, hu⟩, hp⟩ :=
    ((eventually_ge_atTop (m+1)).and
      ((grids C⁻¹ he).and ((hT C C⁻¹ hc he).and sel))).exists
  let _ : NeZero n := ⟨by omega⟩
  let _ : Fintype Ω := fi
  let _ : Nonempty Ω := ne
  obtain ⟨z,hz,hrange,hpick⟩ := hp (u := Function.uncurry u) hG.toGridData
    (fun b => hu.valid b.1 b.2)
  have hclose (q : Cell d n) : ‖(z q).θ - basis (z q).color‖ ≤ C⁻¹ := by
    obtain ⟨b,hb⟩ := hrange q
    rw [← hb]
    exact hu.close b.1 b.2
  obtain ⟨f,hfits,hctrl,herr⟩ := hG.realize z hz
  exact ⟨⟨n,hmn,G,hG,Ω,fi,ne,u,hu,z,hz,hclose,hpick,f,hfits,hctrl,herr⟩⟩

/-- Use a tolerance tending to zero and let the norm cap and the template
length tend to infinity. The selected grid size is at least the stage plus one. -/
theorem chooseSeq (hg : GridExists d) (hT : ToneExists d) (hs : Selection d)
    (x : E d) (r δ : ℝ) (hr : 0 < r) (hδ : 0 < δ) :
    ∃ β a L : ℝ, 0 < β ∧ 0 < a ∧ 1 ≤ L ∧ Nonempty (WSeq x r δ β a L) := by
  obtain ⟨β,a,L,hβ,ha,hL,grids⟩ := hg x r δ hr hδ
  let W := fun m => Classical.choice (window_exists hT hs hr hβ ha hL grids m)
  have grow : Tendsto (fun m : ℕ => m+1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m => Nat.le_succ m) tendsto_id
  have castGrow : Tendsto (fun m : ℕ => (m:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun m : ℕ => (m:ℝ))
      (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have shrink : Tendsto (fun m : ℕ => ((m:ℝ)+1)⁻¹) atTop (𝓝 0) := by
    simpa only [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine ⟨β, a, L, hβ, ha, hL, ⟨?_⟩⟩
  exact {
    N := fun m => (W m).N
    hN := tendsto_atTop_mono (fun m => (W m).large) grow
    npos := fun m => (Nat.succ_pos m).trans_le (W m).large
    C := fun m => (m:ℝ)+1
    hC := castGrow
    one := fun m => le_add_of_nonneg_left (Nat.cast_nonneg m)
    η := fun m => ((m:ℝ)+1)⁻¹
    hη := shrink
    pos := fun m => by positivity
    J := fun m => m+1
    hJ := grow
    G := fun m => (W m).G
    grid := fun m => (W m).grid
    Ω := fun m => (W m).Ω
    fin := fun m => (W m).fin
    ne := fun m => (W m).ne
    u := fun m => (W m).u
    law := fun m => (W m).law
    z := fun m => (W m).z
    valid := fun m => (W m).valid
    close := fun m => (W m).close
    pick := fun m => (W m).pick
    f := fun i m => (W m).f i
    fits := fun m => (W m).fits
    ctrl_f := fun m => (W m).ctrl_f
    approx := fun m => (W m).approx }

/-- Pull all the data back along any index sequence tending to infinity. -/
def subseq (S : WSeq x r δ β a L) (σ : ℕ → ℕ) (h : Tendsto σ atTop atTop) :
    WSeq x r δ β a L where
  N := S.N ∘ σ
  hN := S.hN.comp h
  npos m := S.npos (σ m)
  C := S.C ∘ σ
  hC := S.hC.comp h
  one m := S.one (σ m)
  η := S.η ∘ σ
  hη := S.hη.comp h
  pos m := S.pos (σ m)
  J := S.J ∘ σ
  hJ := S.hJ.comp h
  G m := S.G (σ m)
  grid m := S.grid (σ m)
  Ω m := S.Ω (σ m)
  fin m := S.fin (σ m)
  ne m := S.ne (σ m)
  u m := S.u (σ m)
  law m := S.law (σ m)
  z m := S.z (σ m)
  valid m := S.valid (σ m)
  close m := S.close (σ m)
  pick m := S.pick (σ m)
  f i := S.f i ∘ σ
  fits m := S.fits (σ m)
  ctrl_f m := S.ctrl_f (σ m)
  approx m := S.approx (σ m)

end HTOrbit.WSeq
