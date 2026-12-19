import FourierVerticalPick
/-!
# The paste of a restricted product is valid and equal to its unnormalized actor action
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

namespace OnPaint
open Graph Graph.Color
open scoped Diagram
variable {M : Graph.Model ι (Fin (r+1))} {P : Sheets.Paint ι n}
    {g : Point r→Lifts ι} {α : ι→ℝ} {L R : Space ι≃L[ℝ]Space ι}
    {E : Set (Graph.Ω ι)} {U : Point n→Equiv.Perm (Space ι)}

variable {F : FinPlot ι m} {w : Point m→Equiv.Perm (Space ι)}

lemma decode {Q : Sheets.Paint ι m}
    (h : ∀ t, F.val t=w t*(w (AffinePlot.last m))⁻¹)
    (b : ∀ t z, Slot.Develop.value α R Q t (w (corner 0) z)=w t z) :
    Slot.Develop.decode α R Q=F := by
  let k := fun t => F.val t * (F.val (corner 0))⁻¹
  have c (t : Point m) : k t=w t*(w (corner 0))⁻¹ := by
    simp only [k,h,mul_inv_rev,inv_inv,←mul_assoc,inv_mul_cancel_right]
  have u : Slot.Develop.Represents α R Q k := by
    refine ⟨F.valid.mul (F.valid.inv.atTime _),fun t z => ?_⟩
    obtain ⟨x,rfl⟩ := (w (corner 0)).surjective z
    rw [b,c,Equiv.Perm.mul_apply]
    exact congrArg (w t) ((w (corner 0)).symm_apply_apply x)
  rw [Slot.Develop.correct α R u,← F.normalized]
  exact FiniteSlot.Plot.normalize_eq _ _ ⟨(F.val (corner 0))⁻¹,fun _ => rfl⟩

def joined (R : Space ι≃L[ℝ]Space ι) (g : Point r→Lifts ι)
    (U : Point n→Equiv.Perm (Space ι))
    (s : Fin (m+1)→(Fin (r+1)×Fin (n+1))) (t : Point m) :=
  (U (bary (corner ∘ (Prod.snd ∘ s)) t)).trans
    ((g (bary (corner ∘ (Prod.fst ∘ s)) t)).val.trans R.toEquiv)

lemma joined_value (e : Sheet.Colors α ρ d A (plots P))
    (v : ∀ q, (torus ι).ρ (g q)=Graph.sample M id q)
    (low : ∀ q, torusGauge (g q) 1≤ε) (fit : ε+d*A 1+(ε+d*A 1)≤1/4)
    (b : ε+d*A 1≤ρ) (x : ∀ t, ⇑(U t)=Sheet.paste α Sheet.color (plots P) t)
    (s : Fin (m+1)→(Fin (r+1)×Fin (n+1))) (t : Point m) (z : Space ι) :
    Slot.Develop.value α R ((Color.join M P).pull s) t (joined R g U s (corner 0) z) =
      joined R g U s t z := by
  let f := bary (corner ∘ (Prod.fst ∘ s))
  let w := bary (corner ∘ (Prod.snd ∘ s))
  rw [Slot.Develop.value,plots_join]
  change R (Sheet.paste α Sheet.color (fun j q => Graph.sample M id (f q)*plots P j (w q)) t (R.symm (R (action (g (f (corner 0))) (U (w (corner 0)) z)))))=
    R (action (g (f t)) (U (w t) z))
  rw [ContinuousLinearEquiv.symm_apply_apply,x,x]
  exact congrArg R (paste_action e v low fit b f w t z)

lemma joined_decode (e : Sheet.Colors α ρ d A (plots P))
    (v : ∀ q, (torus ι).ρ (g q)=Graph.sample M id q)
    (low : ∀ q, torusGauge (g q) 1≤ε) (fit : ε+d*A 1+(ε+d*A 1)≤1/4)
    (b : ε+d*A 1≤ρ) (x : ∀ t, ⇑(U t)=Sheet.paste α Sheet.color (plots P) t)
    (s : Fin (m+1)→(Fin (r+1)×Fin (n+1)))
    (h : ∀ t, F.val t=joined R g U s t*(joined R g U s (AffinePlot.last m))⁻¹) :
    Slot.Develop.decode α R ((Color.join M P).pull s)=F :=
  decode h (joined_value e v low fit b x s)

end OnPaint

end HaefligerThurston.Fourier.Vertical
