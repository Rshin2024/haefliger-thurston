import FourierRootSigned
/-!
# Affine interpolation and scalar normalization commute exactly with the expansion chart
-/
noncomputable section
namespace HaefligerThurston.Fourier.Root
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open AffinePlot.Stairs
open scoped Classical Topology ContDiff RealInnerProductSpace Diagram
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tower.Light (inclusion)
variable {ι I J : Type} [Fintype ι] {n r m k b p : ℕ}
    {A W T δ : ℝ}

open ThinArray
open Placement.Linear (ordinary linearMap slots family changed readSlots)
open Placement.Linear.Model (gen red)
open Tower.Light.Samples
variable {D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {α β γ : Weight ℕ} {x : ThinArray.Chains γ D P n}
  {e : (D×P) ≃L[ℝ] Space ι}

variable {E F H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [FiniteDimensional ℝ H] in
lemma compose_linear (d : E≃L[ℝ]F) (e : F≃L[ℝ]H) (x : (ordinary E).A) :
    (linearMap e).linear ((linearMap d).linear x)=(linearMap (d.trans e)).linear x := by
  apply Placement.Linear.Model.on_gen
    (f:=(linearMap e).linear.comp (linearMap d).linear)
    (g:=(linearMap (d.trans e)).linear)
  intro n x
  rw [AddMonoidHom.comp_apply,Placement.Linear.Model.Map.linear_gen,
    Placement.Linear.Model.Map.linear_gen,Placement.Linear.Model.Map.linear_gen]
  rfl

lemma affine_change (L : E≃L[ℝ]F) {v : Fin (n+1)→Rapid.Diff E}
    (h : SmallVertices v) (b : v (Fin.last n)=1)
    (a : SmallVertices (Rapid.linearChange L ∘ v)) :
    Placement.Linear.changed L (affine v) = affine (Rapid.linearChange L ∘ v) := by
  apply Plot.ext_smul
  intro t z
  have e : (Rapid.linearChange L ∘ v) (Fin.last n)=1 := by rw [Function.comp_apply,b,map_one]
  rw [affine_action a e]
  change L ((affine v).val t • (L.symm z))=mix (fun i => L (v i • (L.symm z))) t.val
  rw [affine_action h b,mix_apply,mix_apply,map_sum]
  exact Finset.sum_congr rfl fun _ _ => map_smul _ _ _

def expand (e : (D×P) ≃L[ℝ] Space ι) (γ : Weight ℕ) (i : ℕ) :=
  (stretch D P (γ.val i)).trans e

lemma chart_eq (e : (D×P) ≃L[ℝ] Space ι) (γ : Weight ℕ) (i : ℕ) :
    chart e γ i=(Rapid.linearChange (expand e γ i)).toMonoidHom := rfl

lemma lift_affine (d : E ≃L[ℝ] Space ι) (L : Space ι≃L[ℝ]Space ι)
    {v : Fin (n+1)→Rapid.Diff E} (h : SmallVertices v)
    (b : v (Fin.last n)=1) (l : Close (Rapid.linearChange d ∘ v)) (hn : 0<n) :
    readAt L (lift n (Tail.Bar.push (Rapid.linearChange d).toMonoidHom (bar v))) =
      readAt L ((linearMap d).linear (red (M:=ordinary E) (affine v))) := by
  have c : (Rapid.linearChange d ∘ v) (Fin.last n)=1 := by rw [Function.comp_apply,b,map_one]
  have q : SmallVertices (Rapid.linearChange d ∘ v) := orient_fixed c ▸ l.small
  have a : Tail.Bar.push (Rapid.linearChange d).toMonoidHom (bar v)=bar (Rapid.linearChange d ∘ v) := by
    change Tail.Bar.push _ (Tail.Bar.proj _ (Tuples.simplex (List.ofFn v)))=_
    rw [Tail.Bar.push_proj,induced_simplex,List.map_ofFn]
    rfl
  rw [a]
  change readAt L (reduced (liftBar n (bar _)))=_
  rw [lift_close l,orient_fixed c,readAt_normal _ _ hn,←affine_change d h b q,
    Placement.Linear.Model.Map.linear_red,projected,projected]
  change _ = (Receipt.embed (Space ι)).linear ((linearMap L).linear
      (_root_.HaefligerThurston.Vertical.project _ (red (M:=ordinary (Space ι)) (Placement.Linear.changed d (affine v)))))
  rw [red,map_sub,project_base _ hn,sub_zero]


end HaefligerThurston.Fourier.Root
