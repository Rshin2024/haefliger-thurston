import FiniteDirect.Order
import FiniteDirect.FoldOpen
import FiniteDirect.PlaqueGluing

/-! Pullback of transverse families along graphs of the prescribed finite
regularity and sufficiently small spatial derivative. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box.Fold
open Plaque Filter Set
open scoped Topology ContDiff

variable {n k m j : ℕ} {R : Region n} {T : Data n k} {U : Data n m}

structure Graph (n m k : ℕ) where
  map : Spot n m → Δ k
  raw : Whole n m → Parameters k
  smooth : ContDiff ℝ FiniteDirect.order raw
  law : ∀ p, (map p).val = raw (lift p)

namespace Graph

variable (q : Graph n m k)

def total (p : Spot n m) : Spot n k := (q.map p,p.2)

lemma continuous : Continuous q.total := by
  refine Continuous.prodMk (continuous_induced_rng.mpr ?_) continuous_snd
  exact (q.smooth.continuous.comp lift_cont).congr (fun p => (q.law p).symm)

def slope (p : Spot n m) : Tilt n k := fderiv ℝ (fun z => q.raw (p.1.val,z)) p.2

lemma local_exists {p : Spot n m} (h : Ready T (q.total p) (q.slope p)) :
    ∃ U, ChartAt U p.1 p.2 ∧ Matches U T q.total p := by
  obtain ⟨φ,hr,hf⟩ := Ready.chart (p := p) q.raw q.smooth (q.map p) (q.law p) h
  obtain ⟨U,hu,he⟩ := hf.chart
  exact ⟨U,hu,Matches.of_reads he hr q.continuous (fun z =>
    congrArg (fun t => φ (t,z.2)) (q.law z).symm)⟩

lemma horizontal {p : Spot n m} (h : Matches U T q.total p)
    (hu : ChartAt U p.1 p.2) (ht : Here T (constant n k) (q.map p) p.2) :
    Here U (constant n m) p.1 p.2 := by
  have he : Matches T (constant n k) id (q.total p) := Matches.of_here ht
  apply Matches.to_here (p := p) _ hu
  exact h.comp he q.continuous

private def diag (p : Spot n m) : Δ m × Δ m × E n := (p.1,p.1,p.2)

private lemma glue (hK : IsCompact R.K)
    (h : ∀ p : Spot n m, p.2 ∈ R.K → Ready T (q.total p) (q.slope p)) :
    ∃ U : Data n m, ∀ p : Spot n m, p.2 ∈ R.K →
      ChartAt U p.1 p.2 ∧ Matches U T q.total p := by
  let K := diag '' ((univ : Set (Δ m)) ×ˢ R.K)
  have hc : IsCompact K := (isCompact_univ.prod hK).image
    (continuous_fst.prodMk (continuous_fst.prodMk continuous_snd))
  let x (u : ↥K) : Spot n m := (u.val.1,u.val.2.2)
  have cx : Continuous x :=
    continuous_subtype_val.fst.prodMk continuous_subtype_val.snd.snd
  have recover (u : ↥K) : diag (x u) = u.val := by
    obtain ⟨a,_,he⟩ := u.property
    unfold x
    rw [← he]
    rfl
  have inside (u : ↥K) : (x u).2 ∈ R.K := by
    obtain ⟨a,h₁,he⟩ := u.property
    unfold x
    rw [← he]
    exact h₁.2
  choose W hw he using fun u : ↥K => q.local_exists (h (x u) (inside u))
  let f := fun (u : ↥K) (p : Δ m × Δ m × E n) => W u p.1 p.2.1 p.2.2
  have ha (u : ↥K) : ∀ᶠ v in 𝓝 u, f u =ᶠ[𝓝 v.val] f v := by
    have hj := (isOpen_chartAt (W u)).eventually_mem
      (show x u ∈ {p : Spot n m | ChartAt (W u) p.1 p.2} from hw u)
    filter_upwards [(cx.tendsto u).eventually ((he u).near.and hj)] with v hv
    rw [← recover v]
    exact hv.1.unique (he v) hv.2
  obtain ⟨F,hF⟩ := glue_on hc f ha
  let A : Data n m := fun s t z => F (s,t,z)
  refine ⟨A,fun p hp => ?_⟩
  let u : ↥K := ⟨diag p,p,⟨mem_univ _,hp⟩,rfl⟩
  have hA : Here A (W u) p.1 p.2 := hF u
  obtain ⟨φ,ψ,hφ⟩ := hw u
  exact ⟨⟨φ,ψ,hφ.congr (U := A) (hA.mono fun _ e => e.symm)⟩,(he u).congr_left hA⟩

variable {u : Germ R k}

theorem exists_pull (hK : IsCompact R.K) (hB : R.B ⊆ R.K)
    (h : ∀ p : Spot n m, p.2 ∈ R.K → Ready (rep u) (q.total p) (q.slope p)) :
    ∃ v : Germ R m, Tracks v u q.total := by
  obtain ⟨U,hU⟩ := q.glue hK h
  have hu : Valid R U := by
    refine ⟨fun a x hx => (hU (a,x) hx).1,fun a x hx => ?_⟩
    obtain ⟨ha,he⟩ := hU (a,x) (hB hx)
    exact q.horizontal he ha ((valid u).fixed _ x hx)
  exact ⟨ofData R U hu,fun p hp =>
    (hU p hp).2.congr_left (rep_ofData R U hu p.1 p.2 hp)⟩

end Graph

variable {u : Germ R m} {v : Germ R k} {q : Spot n m → Spot n k}

lemma Tracks.horizontal_on {r : Fin n} {t : ℝ} (h : Tracks u v q)
    (hq : ∀ p : Spot n m, p.2 r = t → ∀ᶠ z in 𝓝 p, (q z).1 = (q p).1)
    (hs : ∀ p, (q p).2 = p.2) : Blank u r t := by
  intro a x hx he
  let p : Spot n m := (a,x)
  have h₁ : ∀ᶠ z in 𝓝 p, (q z).1 = (q p).1 := hq p he
  have h₂ : ∀ᶠ y in 𝓝 x, rep v (q p).1 (q p).1 y = y := by
    have h₃ := (isOpen_chartAt (rep v)).eventually_mem
      (show ((q p).1,x) ∈ {z : Spot n k | ChartAt (rep v) z.1 z.2} from
        (valid v).chart _ _ hx)
    filter_upwards [((continuous_const (y := (q p).1)).prodMk continuous_id).continuousAt.eventually
      h₃] with y hy
    obtain ⟨φ,ψ,hφ⟩ := hy
    exact hφ.identity
  let D (z : Δ m × Δ m × E n) := ((z.1,z.2.2),z.2)
  have hc : Continuous D :=
    (continuous_fst.prodMk continuous_snd.snd).prodMk continuous_snd
  have hb : ∀ᶠ z : Spot n m × Spot n m in 𝓝 (p,p),
      (q z.1).1 = (q p).1 ∧ (q z.2).1 = (q p).1 :=
    ((continuous_fst.tendsto (p,p)).eventually h₁).and
      ((continuous_snd.tendsto (p,p)).eventually h₁)
  filter_upwards [(hc.tendsto (a,a,x)).eventually ((h p hx).and hb),
    (continuous_snd.snd.tendsto (a,a,x)).eventually h₂] with z hz hy
  exact hz.1.mpr (by
    rw [same,hz.2.1,hz.2.2,hs,hs]
    exact hy)

end FiniteTransport.Box.Fold
