import FourierVerticalShift
/-!
# Rapid differences and changes of variables for uniformly bounded backgrounds
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {W : Witness a}
    {x : I→E→F} {y : I→E→E} {A : I→E→L[ℝ]E}

structure Limited (x : I→E→F) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (x i)
  norm : ∀ n, ∃ C, 0≤C ∧ ∀ i, Rapid.Size (x i) n C

lemma limited {q : I→Space ι→Space ι} (h : Uniform q) : Limited q := by
  refine ⟨h.1,fun n => ?_⟩
  obtain ⟨C,c⟩ := h.2 n
  exact ⟨max C 0,le_max_right ..,fun i => (c i).mono le_rfl (le_max_left ..)⟩

lemma Limited.lift (d : Limited y) (n : ℕ) :
    Limited (fun i => ContinuousLinearMap.inr ℝ (Param n) E ∘ y i ∘
      ContinuousLinearMap.snd ℝ (Param n) E) := by
  let L := ContinuousLinearMap.snd ℝ (Param n) E
  let M := ContinuousLinearMap.inr ℝ (Param n) E
  refine ⟨fun i => M.contDiff.comp ((d.smooth i).comp L.contDiff),fun r => ?_⟩
  obtain ⟨C,h,b⟩ := d.norm r
  exact ⟨C,h,fun i => Gauge.post (ContinuousLinearMap.norm_inr_le_one ..)
    ((d.smooth i).comp L.contDiff) (Gauge.pre (ContinuousLinearMap.norm_snd_le ..)
      (d.smooth i) (b i))⟩

lemma Limited.snd (d : Limited x) (n : ℕ) :
    Limited (fun i => x i ∘ ContinuousLinearMap.snd ℝ (Param n) E) := by
  refine ⟨fun i => (d.smooth i).comp contDiff_snd,fun r => ?_⟩
  obtain ⟨C,h,b⟩ := d.norm r
  exact ⟨C,h,fun i => Gauge.pre (ContinuousLinearMap.norm_snd_le ..) (d.smooth i) (b i)⟩

lemma Limited.difference (d : Limited x) (u : ThinArray.Field W y) :
    ThinArray.Field W (fun i => x i ∘ (y i + id) - x i) := by
  refine ⟨fun i => ((d.smooth i).comp ((u.smooth i).add contDiff_id)).sub (d.smooth i),
    fun n => ?_⟩
  obtain ⟨C,h,b⟩ := d.norm (n+1)
  obtain ⟨v,hv,e⟩ := u.norm (n+1)
  obtain ⟨B,hB,t⟩ := Rapid.rate_bounded W.nonneg hv
  have g : 1≤B+1 := le_add_of_nonneg_left hB
  have a : 0≤Gauge.variation C (B+1) n := h.trans (Gauge.variation_le h (by positivity) n)
  refine ⟨_,Rapid.rate_scale a hv,fun i => ?_⟩
  have p : Rapid.Size (fderiv ℝ (id : E→E)) n (B+1) := by
    intro z j _
    rw [norm_iteratedFDeriv_fderiv]
    exact (Rapid.id_bound _ (Nat.succ_pos _) _).trans g
  have q : Rapid.Size (fderiv ℝ (y i+id)) n (B+1) :=
    Gauge.shift_bound (u.smooth i) ((e i).mono le_rfl (t i))
  have m : Rapid.Size (y i+id-id) n (v i) := by
    rw [add_sub_cancel_right];exact (e i).mono (Nat.le_succ _) le_rfl
  exact Gauge.difference (d.smooth i) ((u.smooth i).add contDiff_id) contDiff_id g
    (b i) q p m

lemma linear_shift (u : ThinArray.Field W x) (b : Limited y)
    (c : ∃ C, 0≤C ∧ ∀ i, ‖A i‖≤C) :
    ThinArray.Field W (fun i => x i ∘ (y i+⇑(A i))) := by
  obtain ⟨C,hc,t⟩ := c
  refine ⟨fun i => (u.smooth i).comp ((b.smooth i).add (A i).contDiff),fun n => ?_⟩
  obtain ⟨d,hd,hv⟩ := u.norm n
  obtain ⟨B,hB,p⟩ := b.norm (n+1)
  have k : 1≤B+C+1 := le_add_of_nonneg_left (by positivity)
  refine ⟨_,Rapid.rate_scale (by positivity : (0:ℝ)≤(n.factorial:ℝ)*(B+C+1)^n) hd,fun i => ?_⟩
  have m : Rapid.Size (fderiv ℝ (y i+⇑(A i))) n (B+C+1) := by
    intro z j e
    rw [norm_iteratedFDeriv_fderiv,iteratedFDeriv_add ((b.smooth i).of_le (by simp))
      (A i).contDiff,Pi.add_apply]
    apply (norm_add_le _ _).trans
    refine le_trans (add_le_add (p i z _ (Nat.succ_le_succ e)) ?_)
      (le_add_of_nonneg_right zero_le_one)
    change ‖iteratedFDeriv ℝ (j+1) (A i ∘ id) z‖≤C
    exact ((A i).norm_iteratedFDeriv_comp_left (show ContDiffAt ℝ ∞ id z from contDiffAt_id)
      (by simp)).trans ((mul_le_of_le_one_right (norm_nonneg _) (Rapid.id_bound _ (Nat.succ_pos _) _)).trans (t i))
  exact Gauge.resize (Gauge.compose (u.smooth i) ((b.smooth i).add (A i).contDiff) k
    (hv i) m) le_rfl (le_of_eq (mul_right_comm ..))


end HaefligerThurston.Fourier.Vertical
