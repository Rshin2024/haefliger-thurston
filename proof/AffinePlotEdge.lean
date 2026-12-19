import AffinePlotPrism

/-!
# The edge class and affine straightening in degree one

An edge has both endpoints at the unique normalized vertex. In the
prism for an edge the two vertical sides are equal. Their terms cancel
even though the chain complex retains all degenerate simplices.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot
open Rapid Finsupp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma only_point (t : Point 0) : t = last 0 := by
  apply Subtype.ext
  funext i
  fin_cases i
  have ht := weights t
  rw [Fin.sum_univ_one] at ht
  exact ht.trans (by simp)

lemma only_vertex (σ τ : Plot E 0) : σ = τ := by
  apply Plot.ext
  intro t
  rw [only_point t,σ.based,τ.based]

abbrev FirstQuotient (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Chain E 1 ⧸ (d₂ (E:=E)).range

def project : Chain E 1 →ₗ[ℤ] FirstQuotient E := (d₂ (E:=E)).range.mkQ

lemma project_zero (v : Chain E 1) :
    project v = 0 ↔ v ∈ (d₂ (E:=E)).range :=
  Submodule.Quotient.mk_eq_zero _

lemma project_boundary (w : Chain E 2) : project (d₂ w) = 0 :=
  (project_zero _).mpr ⟨w,rfl⟩

variable [FiniteDimensional ℝ E] {n : ℕ}

def bar₁ (x : Diff E) := affine ![x,1]
def class₁ (x : Diff E) : FirstQuotient E := project (atom (bar₁ x))

lemma two_vertices {x : Diff E} (h : gauge x 1 ≤ 1/4) : SmallVertices ![x,1] := by
  intro i
  fin_cases i
  · exact h
  · change gauge (1:Diff E) 1 ≤ 1/4
    rw [gauge_one]; norm_num

lemma bar₂_faces {x y : Diff E} (hx : small x) (hy : small y) :
    (bar₂ x y).face 0 = bar₁ y ∧
    (bar₂ x y).face 1 = bar₁ (x*y) ∧ (bar₂ x y).face 2 = bar₁ x := by
  refine ⟨?_,?_,?_⟩
  · apply affine_face (pair_small hx hy) rfl (two_vertices (small_le hy)) rfl _ 1
    intro j
    rw [mul_one]
    fin_cases j <;> rfl
  · apply affine_face (pair_small hx hy) rfl
      (two_vertices ((small_product hx hy).trans (by norm_num))) rfl _ 1
    intro j
    rw [mul_one]
    fin_cases j <;> rfl
  · apply affine_face (pair_small hx hy) rfl (two_vertices (small_le hx)) rfl _ y
    intro j
    fin_cases j
    · rfl
    · exact (one_mul y).symm

lemma class₁_mul {x y : Diff E} (hx : small x) (hy : small y) :
    class₁ (x*y) = class₁ x + class₁ y := by
  obtain ⟨a,b,c⟩ := bar₂_faces hx hy
  have e := project_boundary (atom (bar₂ x y))
  rw [d₂_atom,a,b,c,map_add,map_sub] at e
  unfold class₁
  symm
  exact sub_eq_zero.mp (by rw [← e]; abel)

namespace Prism

def line (σ : Plot E n) (a b : Mark n) := atom (sweep σ ![a,b])

lemma dtri {σ : Plot E n} (h : Thin σ) (a b c : Mark n) :
    d₂ (tri σ a b c) = line σ b c - line σ a c + line σ a b := by
  let v := ![a,b,c]
  have h₀ : (fun j => v ((0:Fin 3).succAbove j)) = ![b,c] := by
    funext j; fin_cases j <;> rfl
  have h₁ : (fun j => v ((1:Fin 3).succAbove j)) = ![a,c] := by
    funext j; fin_cases j <;> rfl
  have h₂ : (fun j => v ((2:Fin 3).succAbove j)) = ![a,b] := by
    funext j; fin_cases j <;> rfl
  change d₂ (atom (sweep σ v)) = _
  rw [d₂_atom,sweep_face h,sweep_face h,sweep_face h,h₀,h₁,h₂]
  rfl

lemma line_side {σ : Plot E (n+1)} (h : Thin σ) (i : Fin (n+2)) (a b : Mark n) :
    line (σ.face i) a b = line σ (liftFace i a) (liftFace i b) := by
  rw [line,line,sweep_side h]
  apply congrArg (fun w => atom (sweep σ w))
  funext j
  fin_cases j <;> rfl

lemma vertical {σ : Plot E 1} (h : Thin σ) :
    line σ (low 0) (high 0) = line σ (low 1) (high 1) := by
  have e := congrArg (fun τ : Plot E 0 => line τ (low 0) (high 0))
    (only_vertex (σ.face 1) (σ.face 0))
  simp only [line_side h,lift_low,lift_high] at e
  exact e

lemma edge_boundary {σ : Plot E 1} (h : Thin σ) :
    d₂ (band σ 0 1) = atom (bar₁ (σ.val (corner 0))) - atom σ := by
  have hu : ![high 0,high 1] = (high : Fin 2 → Mark 1) := by
    funext i; fin_cases i <;> rfl
  have hl : ![low 0,low 1] = (low : Fin 2 → Mark 1) := by
    funext i; fin_cases i <;> rfl
  have hv : (fun i : Fin 2 => σ.val (corner i)) = ![σ.val (corner 0),1] := by
    funext i
    fin_cases i
    · rfl
    · exact σ.based
  rw [band,map_sub,dtri h,dtri h,vertical h]
  simp only [line,hu,hl,sweep_low h,sweep_high h,hv,bar₁]
  abel

lemma straight_edge {σ : Plot E 1} (h : Thin σ) :
    project (atom σ) = class₁ (σ.val (corner 0)) := by
  have e := project_boundary (band σ 0 1)
  rw [edge_boundary h,map_sub] at e
  exact (sub_eq_zero.mp e).symm

end Prism
end HaefligerThurston.AffinePlot
