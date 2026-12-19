import FourierSlotAxis
/-!
# Compressed finite slots and smooth tail labels share the same collar identities
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open ThinArray ThinArray.Slit
variable {I : Type} {a : Weight I} {W : Witness a} {s : I→ℝ}
   {N j : ℕ} {σ : Localize.Label ι N}

open Graph Graph.Color
variable {κ : Type} {w : (ι→ℤ)→κ} {K : I→ℕ} {M : I→Localize.Markers ι N}
    {v : I→Set ι} {q : I→ι→ℝ}
    {G : I→Palette ι κ (Fin (n+1))}
    {Y : ∀ i, Wrapped (q i) w (s i) B (G i)}
    {l : I→Space ι ≃L[ℝ] Space ι}

lemma Axis.direct (u : I→Axis ι) {t : I→ℝ} (h : ∀ i,0≤t i) (W : Witness a) :
    Rapid.Moderate W.val (fun i => ‖((u i).change (-(t i))).toContinuousLinearMap‖) := by
  refine ⟨fun _ => norm_nonneg _,3,0,by norm_num,le_rfl,fun i => ?_⟩
  rw [zero_mul,exp_zero,mul_one]
  exact ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun x => (u i).compress _ x (h _))

lemma Axis.reverse (u : I→Axis ι) {t : I→ℝ} (h : ∀ i,t i≤W.val i) :
    Rapid.Moderate W.val (fun i => ‖((u i).change (-(t i))).symm.toContinuousLinearMap‖) := by
  refine ⟨fun _ => norm_nonneg _,3,1,by norm_num,zero_le_one,fun i => ?_⟩
  rw [one_mul]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  change ‖((u i).change (-(t i))).symm x‖≤_
  rw [Axis.inverse_apply,neg_neg]
  exact ((u i).size _ _).trans (mul_le_mul_of_nonneg_right
    (by linarith [exp_le_exp.mpr (h i),one_le_exp_iff.mpr (W.nonneg i)]) (norm_nonneg _))

lemma keeps_fit (g : good b M K s A G) (e : ∀ i,K i≤b) (r : ∀ i, Preserves (l i) (v i))
    (h : ∀ i, s i*A 1≤1/4) :
    fit (fun i => push (l i) ∘ (Y i).perm) (fun i => reserved (M i) (v i)) := by
  refine ⟨band N/4,div_pos (spaced _).pos (by norm_num),Eventually.of_forall ?_⟩
  intro i t p u hu z hz
  rw [dist_eq_norm] at hz
  exact shift (r i) hu (e i) (g i) (h i) t hz.le

variable [Nonempty ι]

theorem compressed (g : good b M K s A G) (e : ∀ i,K i≤b)
    (h : ∀ i, s i*A 1 ≤ band N/8) (hs : Assembly.Rates.Rapid W.val s)
    (p : ∀ i,0≤s i) (hb : ∀ r,0≤B r) (low : ∀ i,s i*B 1≤1/2)
    (r : ∀ i, Preserves (l i) (v i))
    (hu : Rapid.Moderate W.val (fun i => ‖(l i).toContinuousLinearMap‖))
    (hz : Rapid.Moderate W.val (fun i => ‖(l i).symm.toContinuousLinearMap‖)) :
    ∃ u : Array W (fun i => reserved (M i) (v i)) (fun i => push (l i) ∘ (Y i).perm),
      (∀ i z y, (z,y)∈reserved (M i) (v i) →
        FiniteSlot.Align (u.plot i).val (u.plot i).val z (z+y)) ∧
      ∀ t : Choice I n, Describes (u.label.val t).val (fun i z => (u.plot i).val (t i) z) := by
  obtain ⟨u,_⟩ := realize (Y:=Y) g e h hs p hb low
  have f := u.push l hu hz (keeps_fit g e r (fun i => by linarith [h i,(spaced N).small]))
  exact ⟨f,fun i _ _ a => (aligned (P:=Y i) (r i) a (e i) (g i) (h i)).shift _ _,f.based⟩


end HaefligerThurston.Fourier.Slot
