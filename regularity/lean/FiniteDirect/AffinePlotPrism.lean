import FiniteDirect.AffinePlotNaturality

/-!
# The three tetrahedra of the straightening prism

The signed prism identity holds before quotienting out degeneracies.
For a small cycle the edge prisms therefore cancel exactly.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot.Prism
open Rapid Finsupp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {n : ℕ}

def tri (σ : Plot E n) (a b c : Mark n) := atom (sweep σ ![a,b,c])
def tet (σ : Plot E n) (a b c d : Mark n) := atom (sweep σ ![a,b,c,d])

lemma dtet {σ : Plot E n} (h : Thin σ) (a b c d : Mark n) :
    d₃ (tet σ a b c d) = tri σ b c d - tri σ a c d + tri σ a b d - tri σ a b c := by
  let v := ![a,b,c,d]
  have h₀ : (fun j => v ((0:Fin 4).succAbove j)) = ![b,c,d] := by
    funext j; fin_cases j <;> rfl
  have h₁ : (fun j => v ((1:Fin 4).succAbove j)) = ![a,c,d] := by
    funext j; fin_cases j <;> rfl
  have h₂ : (fun j => v ((2:Fin 4).succAbove j)) = ![a,b,d] := by
    funext j; fin_cases j <;> rfl
  have h₃ : (fun j => v ((3:Fin 4).succAbove j)) = ![a,b,c] := by
    funext j; fin_cases j <;> rfl
  change d₃ (atom (sweep σ v)) = _
  rw [d₃_atom,sweep_face h,sweep_face h,sweep_face h,sweep_face h,h₀,h₁,h₂,h₃]
  rfl

lemma tri_side {σ : Plot E (n+1)} (h : Thin σ) (i : Fin (n+2)) (a b c : Mark n) :
    tri (σ.face i) a b c = tri σ (liftFace i a) (liftFace i b) (liftFace i c) := by
  rw [tri,tri,sweep_side h]
  apply congrArg (fun w => atom (sweep σ w))
  funext j
  fin_cases j <;> rfl

lemma lift_low (i : Fin (n+2)) (j : Fin (n+1)) : liftFace i (low j) = low (i.succAbove j) := by
  simp only [liftFace,low,bary_corner,facePoints]

lemma lift_high (i : Fin (n+2)) (j : Fin (n+1)) : liftFace i (high j) = high (i.succAbove j) := by
  simp only [liftFace,high,bary_corner,facePoints]

def band (σ : Plot E n) (i j : Fin (n+1)) :=
  tri σ (low i) (high i) (high j) - tri σ (low i) (low j) (high j)

def edgePrism : Chain E 1 →ₗ[ℤ] Chain E 2 :=
  linearCombination ℤ fun σ => band σ 0 1

def trianglePrism : Chain E 2 →ₗ[ℤ] Chain E 3 :=
  linearCombination ℤ fun σ =>
    tet σ (low 0) (high 0) (high 1) (high 2) -
    tet σ (low 0) (low 1) (high 1) (high 2) +
    tet σ (low 0) (low 1) (low 2) (high 2)

lemma band_side {σ : Plot E 2} (h : Thin σ) (i : Fin 3) :
    edgePrism (atom (σ.face i)) = band σ (i.succAbove 0) (i.succAbove 1) := by
  rw [edgePrism,atom,linearCombination_single,one_smul,band,band,tri_side h,tri_side h]
  simp only [lift_low,lift_high]

lemma side_sum {σ : Plot E 2} (h : Thin σ) :
    edgePrism (d₂ (atom σ)) = band σ 1 2 - band σ 0 2 + band σ 0 1 := by
  rw [d₂_atom,map_add,map_sub,band_side h,band_side h,band_side h]
  rfl

lemma ends {σ : Plot E 2} (h : Thin σ) :
    tri σ (high 0) (high 1) (high 2) = realize₂ (read₂ (atom σ)) ∧
      tri σ (low 0) (low 1) (low 2) = atom σ := by
  have hh : ![high 0,high 1,high 2] = (high : Fin 3 → Mark 2) := by
    funext i; fin_cases i <;> rfl
  have hl : ![low 0,low 1,low 2] = (low : Fin 3 → Mark 2) := by
    funext i; fin_cases i <;> rfl
  rw [tri,tri,hh,hl,sweep_low h,sweep_bar h,realize_read]
  exact ⟨rfl,rfl⟩

lemma trianglePrism_atom (σ : Plot E 2) :
    trianglePrism (atom σ) =
      tet σ (low 0) (high 0) (high 1) (high 2) -
      tet σ (low 0) (low 1) (high 1) (high 2) +
      tet σ (low 0) (low 1) (low 2) (high 2) := by
  rw [trianglePrism,atom,linearCombination_single,one_smul]

set_option maxHeartbeats 450000 in
lemma boundary_atom {σ : Plot E 2} (h : Thin σ) :
    d₃ (trianglePrism (atom σ)) =
      realize₂ (read₂ (atom σ)) - atom σ - edgePrism (d₂ (atom σ)) := by
  rw [trianglePrism_atom,map_add,map_sub,dtet h,dtet h,dtet h,side_sum h,
    (ends h).1,(ends h).2]
  unfold band
  abel

theorem boundary (v : Chain E 2) (h : ∀ σ ∈ v.support, Thin σ) :
    d₃ (trianglePrism v) = realize₂ (read₂ v) - v - edgePrism (d₂ v) := by
  have H := on_support (d₃.comp trianglePrism)
    (realize₂.comp read₂ - LinearMap.id - edgePrism.comp d₂) v
  simp only [LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] at H
  exact H (fun σ hσ => boundary_atom (h σ hσ))

end FiniteOrderTools.AffinePlot.Prism
