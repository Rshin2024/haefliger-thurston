import FourierRootDecode
/-!
# Size and projection of the genuine affine interpolation before taking any quotient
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

open Placement.Linear (ordinary linearMap)
open Placement.Linear.Model (gen red)
variable {v : Fin (n+1)→Pieces ι} {L : Space ι ≃L[ℝ] Space ι}


abbrev tuples (v : Fin (n+1)→Pieces ι) := fun i => (v i).val

lemma small (h : Close (tuples v)) (b : tuples v (Fin.last n)=1) : SmallVertices (tuples v) :=
  orient_fixed b ▸ h.small

lemma diameter (h : Close (tuples v)) (x : Space ι) (i j : Fin (n+1)) :
    ‖action (AffinePlot.Sheets.extend (v i)) x-action (AffinePlot.Sheets.extend (v j)) x‖ ≤ 1/4 := by
  let g := AffinePlot.Sheets.extend (v i)
  let f := AffinePlot.Sheets.extend (v j)
  have b : torusGauge (g*f⁻¹) 1≤1/4 := (extension_ratio _ _ _).le.trans (h i j)
  have e : ‖action (g*f⁻¹) (action f x)-action f x‖≤1/4 :=
    ((Tame.size _ 1 (action f x)).value).trans b
  rwa [action_mul,Function.comp_apply,action_inv] at e

lemma near_mix {x : Fin (n+1)→Space ι} {y : Space ι} (h : ∀ i, ‖x i-y‖≤δ) (t : Point n) :
    ‖mix x t.val-y‖≤δ := by
  rw [←mix_const y t,←mix_sub,mix_apply]
  apply (norm_sum_le ..).trans
  calc
    _≤∑ i, t.val i*δ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_of_nonneg (AffinePlot.positive t i)]
      exact mul_le_mul_of_nonneg_left (h i) (AffinePlot.positive _ _)
    _=δ := by rw [←Finset.sum_mul,weights,one_mul]

def interpolate (h : Close (tuples v)) (b : tuples v (Fin.last n)=1) :=
  mixed v (small h b) b

lemma short (h : Close (tuples v)) (b : tuples v (Fin.last n)=1) (s t : Point n) :
    SmallLift (AffinePlot.Sheets.extend (interpolate h b s * (interpolate h b t)⁻¹)) := by
  rw [map_mul,map_inv]
  intro x
  let z := action (AffinePlot.Sheets.extend (interpolate h b t))⁻¹ x
  have e : action (AffinePlot.Sheets.extend (interpolate h b t)) z=x := Equiv.apply_symm_apply ..
  change ‖action (AffinePlot.Sheets.extend (interpolate h b s)) z-x‖≤1/4
  rw [←e]
  unfold interpolate
  rw [mixed_extension v (small h b) b s z,mixed_extension v (small h b) b t z]
  apply near_mix
  intro i
  rw [norm_sub_rev]
  exact near_mix (fun j => diameter h z j i) t

def letter (h : Close (tuples v)) (b : tuples v (Fin.last n)=1) :
    Graph.Model ι (Fin (n+1)) where
  vertex := Tower.Light.inclusion ι ∘ v
  value a := Tower.Light.inclusion ι (interpolate h b (Graph.coordinates a))
  valid j := by
    rw [Graph.coords_corner]
    exact congrArg (Tower.Light.inclusion ι) (Subtype.ext (affine_corner (small h b) b j))

lemma coordinates (t : Point n) : Graph.coordinates (Diagram.Bary.ofWeights id t) = t := by
  apply Subtype.ext
  funext i
  simp [Graph.coordinates,Graph.coeff,Diagram.Bary.ofWeights]

lemma letter_sample (h : Close (tuples v)) (b : tuples v (Fin.last n)=1) (t : Point n) :
    Graph.sample (letter h b) id t=Tower.Light.inclusion ι (interpolate h b t) := by
  unfold Graph.sample letter
  dsimp only
  rw [coordinates]

lemma letter_section (h : Close (tuples v)) (b : tuples v (Fin.last n)=1) :
    Localize.actual (letter h b)=Gauge.sectionOf (Tower.Light.inclusion ι ∘ v) := by
  apply Diagram.Family.ext
  · rfl
  funext t y
  obtain ⟨x,rfl⟩ := (project_quotient ι).surjective y
  change (Tower.Light.inclusion ι (interpolate h b (Graph.coordinates t))).val (project x)=_
  rw [←Graph.restore t]
  rw [coordinates]
  have u := Gauge.section_formula (f:=Tower.Light.inclusion ι ∘ v) (w:=AffinePlot.Sheets.extend ∘ v)
    (v:=id) (fun _ => rfl) (Graph.coordinates t) x (fun i j =>
      (diameter h x i j).trans_lt (by norm_num))
  exact (descend_project (AffinePlot.Sheets.extend (interpolate h b _)) _).trans
    ((congrArg project (mixed_extension v (small h b) b (Graph.coordinates t) x)).trans u.symm)


end HaefligerThurston.Fourier.Root
