import FourierPassActor
/-!
# The actor maps both ordinary and paired inputs to their next envelopes
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

def shift (ι : Type) [Fintype ι] (K : ℕ→ℝ) := fun r => overhead ι r*K r

lemma shift_ge (ι : Type) [Fintype ι] (ha : ∀ r, 1≤K r) (r : ℕ) : K r ≤ shift ι K r :=
  le_mul_of_one_le_left (zero_le_one.trans (ha _)) (overhead_ge _ _)

lemma cloud_mono (hk : k≤l) (he : ε≤δ) (hc : ∀ r, M r≤K r) :
    cloud ι l ε r₀ M ⊆ cloud ι k δ r₀ K :=
  fun _ h => ⟨h.1,((Tame.gauge_mono _ hk).trans h.2.1).trans he,
    fun r e => (h.2.2 r e).trans (hc r)⟩

lemma pairs_mono {U V : Set (Actual ι)} (e : U⊆V) (h : ε≤δ) :
    pairs U ε ⊆ pairs V δ :=
  fun _ t => ⟨e t.1,e t.2.1,t.2.2.mono h⟩


variable [DecidableEq ι] {a b c d : Actual ι} {p₀ p₁ p₂ u : ℕ}

namespace Row
variable (w : Row ι t p₀ u r₀ M a b) (ht : 0<t) (hu : t≤1/4)
    (hc : ∀ r, M r≤K r) (hr : 1≤r₀) (x : c∈cloud ι l (t^p₁) r₀ K)

omit [DecidableEq ι] in
lemma simple (hu : t≤1/4) : t≤1 := hu.trans (by norm_num)

include w ht hu x

lemma low (e : r≤u) (f : r≤l) (e₀ : 1≤r) :
    torusGauge (move (Mix.pick a) (Mix.pick b) (Mix.pick c)) r ≤ overhead ι r*t⁻¹ := by
  have hv := pow_le_one₀ ht.le (simple hu) (n:=p₁)
  have hg := (Tame.gauge_mono _ f).trans (x.2.1.trans hv)
  exact move_size w.chart.1 w.chart.2
    ((Tame.gauge_mono _ e₀).trans hg) e₀ (w.old _ e).1 (w.old _ e).2
    (hg.trans (one_le_inv₀ ht |>.mpr (simple hu)))

include hc hr

lemma send (e : order k P≤u) (f : order k P≤l)
    (h₀ : P+2≤p₀) (h₁ : P+2≤p₁) (hp : 1≤P)
    (tax : t*fee k P (overhead ι (order k P)) ≤ 1) :
    a*c*b⁻¹ ∈ cloud ι k (t^P) r₀ (shift ι K) ∧
    Mix.pick (a*c*b⁻¹) = move (Mix.pick a) (Mix.pick b) (Mix.pick c) := by
  have hf := order_ge k P
  have h : Near (t^(P+2)) (action (Mix.pick c)) id := fun v =>
    ((Tame.size _ _ v).value).trans
      (x.2.1.trans (pow_le_pow_of_le_one ht.le (simple hu) h₁))
  have hm := move_close w.chart.1
    (w.close.mono (pow_le_pow_of_le_one ht.le (simple hu) h₀)) h
  let y := move (Mix.pick a) (Mix.pick b) (Mix.pick c)
  have hv := w.low ht hu x e f (by omega)
  have hy : torusGauge y k ≤ t^P :=
    torusGauge_le (recover ht (simple hu) tax (regular y) hm.small ((Tame.size y _).mono le_rfl hv))
  have pro : (torus ι).ρ y = _ := row_projects w x.1
  have hs : SmallLift y := fun v => ((Tame.size y k v).value).trans
    (hy.trans ((pow_le_of_le_one ht.le (simple hu) (by omega)).trans hu))
  have eq : Mix.pick (a*c*b⁻¹)=y := (torus ι).selected_eq hs pro
  refine ⟨?_,eq⟩
  change (torus ι).ρ _ = _ ∧ _
  rw [eq]
  refine ⟨pro,hy,fun r er => ?_⟩
  have a₁ := ((Tame.gauge_mono _ (by omega : 1≤l)).trans x.2.1).trans
    (pow_le_one₀ ht.le (simple hu))
  exact move_size w.chart.1 w.chart.2 a₁ (hr.trans er)
    ((w.high r er).1.trans (hc _)) ((w.high r er).2.trans (hc _)) (x.2.2 r er)

end Row

end HaefligerThurston.Fourier.Tower.Pass
