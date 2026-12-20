import FourierMixPrices
/-!
# Charging the actual conjugation estimate to the adaptive radius

The same account pays both nominal and double-precision calculations.
Only the active derivative order of each bounded raw prefix is used.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets Finset

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k j K M i : ℕ}
  {s : Schedule ι H n} {U : Set (Lifts ι)} {g : Lifts ι} {c : ℕ → ℝ}
  {p : Bootstrap.Parameters} {X : Bootstrap.Tower p}

structure Account (X : Bootstrap.Tower p) (i : ℕ) (U : Set (Lifts ι)) (K : ℕ) : Prop where
  ok : X.Ready i
  offset : Cut.offset ι 0 ≤ p.s
  cover : ∃ M c, K≤M ∧ Raw X i M c U

structure Mesh (X : Bootstrap.Tower p) (i : ℕ) (s : Schedule ι H n) : Prop where
  rad : X.L i ≤ s.h
  tight : accuracy X i ≤ s.t^(n+2)

lemma Account.mono (a : Account X i U K) (e : M≤K) : Account X i U M := by
  obtain ⟨L,c,he,h⟩ := a.cover
  exact ⟨a.ok,a.offset,L,c,e.trans he,h⟩

lemma Account.prefix (a : Account X i U K) (u : Old U K g) :
    torusGauge g 1 ≤ 1/2 ∧ Priced X i g := by
  obtain ⟨M,c,hM,e⟩ := a.cover
  obtain ⟨w,hw,hg,rfl⟩ := u
  exact ⟨e.small hg (hw.trans hM),e.priced hg (hw.trans hM) a.ok⟩

lemma Account.factor_le [Nonempty ι] (a : Account X i U K) (u : Old U K g)
    {L : ℝ} (h : X.L i ≤ L) :
    tailFactor ι (X.order i-1) 2 (torusGauge g (X.order i)) L (2*2*euclid ι L) ≤
      accuracy X i := by
  have he := scalar_factor a.ok a.offset (a.prefix u).2 h (le_refl _)
  have hu := Tame.gauge_nn g (X.order i)
  have hb := (X.L_ge i).trans h
  have hl := euclid_one (ι:=ι) hb
  have hp := Phase.Lift.price_nn ι (X.order i-1)
  exact (le_mul_of_one_le_left (by unfold tailFactor;positivity)
    (le_add_of_nonneg_right (Nat.cast_nonneg _))).trans he

lemma Account.passage [Nonempty ι] (a : Account X i U K) (b : Mesh X i s)
    (u : Old U K g) (h : room ι n k*s.h ≤ H.val) (e : s.Live (k+turn ι n)) :
    Passage (asLift g) (X.order i-1) (n+2) 2 (torusGauge g (X.order i)) s.t H.val
      (s.rad k) (s.bound k) := by
  have hc := (a.prefix u).1
  have hd := (enough a.ok a.offset).2
  have ht := (charge s k).trans (le_add_of_nonneg_right
    (pow_nonneg (s.nn (k+turn ι n)) (shortExp ι n)))
  have hr := (s.range k).inner
  refine ⟨s.pos,s.unit,s.nn _,H.property,hr,(s.range k).outer,by omega,by norm_num,
    Tame.gauge_nn _ _,Cut.first hc,Cut.derivatives hc,by omega,?_,
    (spread s k h).trans (s.range _).outer,?_,Stage.gentle_of_ready s.pos.le ht (s.ready e)⟩
  · rw [show X.order i-1+1=X.order i by omega]
    exact Tame.size g _
  · intro m hm
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast (mem_Ico.mp hm).1
    have hv := s.rad_mono (Nat.zero_le k)
    rw [s.rad_zero] at hv
    exact (a.factor_le u (b.rad.trans (hv.trans (le_mul_of_one_le_left
      (zero_le_one.trans hr) hm')))).trans (b.tight.trans
        (pow_le_pow_of_le_one s.pos.le s.unit (by omega)))

end HaefligerThurston.Fourier.Tower.Mix
