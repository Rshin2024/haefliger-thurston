import ThinPlotBar

/-!
# Every thin-array one-chain bounds

The two triangles of the straightening prism are actual simultaneous
smooth plots. The face equations hold on a common tail, which suffices
because the edge class is insensitive to any finite exceptional slots.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] {a : Weight I} {n : ℕ}

lemma Simplex.thin (σ : Simplex a D P n) : ∀ᶠ i in cofinite, Thin (σ.val i) := by
  obtain ⟨_,h⟩ := σ.property
  exact h.thin

lemma prism_triangle (σ : Simplex a D P n) (p q r : Mark n) :
    edgeClass (σ.sweep ![p,r]) =
      edgeClass (σ.sweep ![p,q]) + edgeClass (σ.sweep ![q,r]) := by
  let v := ![p,q,r]
  have h₀ : (fun j => v ((0:Fin 3).succAbove j)) = ![q,r] := by
    funext j; fin_cases j <;> rfl
  have h₁ : (fun j => v ((1:Fin 3).succAbove j)) = ![p,r] := by
    funext j; fin_cases j <;> rfl
  have h₂ : (fun j => v ((2:Fin 3).succAbove j)) = ![p,q] := by
    funext j; fin_cases j <;> rfl
  have e (j : Fin 3) : edgeClass ((σ.sweep v).face j) =
      edgeClass (σ.sweep (fun i => v (j.succAbove i))) := by
    apply edge_congr
    filter_upwards [σ.thin] with i hi
    exact Prism.sweep_face hi v j
  have h := edge_triangle (σ.sweep v)
  rwa [e,e,e,h₀,h₁,h₂] at h

lemma prism_vertical (σ : Simplex a D P 1) :
    edgeClass (σ.sweep ![low 0,high 0]) = edgeClass (σ.sweep ![low 1,high 1]) := by
  apply edge_congr
  filter_upwards [σ.thin] with i hi
  exact Finsupp.single_left_injective (by decide : (1:ℤ) ≠ 0) (Prism.vertical hi)

lemma prism_source (σ : Simplex a D P 1) :
    edgeClass (σ.sweep ![low 0,low 1]) = edgeClass σ := by
  have e : ![low 0,low 1] = (low : Fin 2 → Mark 1) := by funext j;fin_cases j <;> rfl
  rw [e]
  apply edge_congr
  filter_upwards [σ.thin] with i hi
  exact Prism.sweep_low hi

lemma prism_target (σ : Simplex a D P 1) :
    edgeClass (σ.sweep ![high 0,high 1]) = edgeClass (line (σ.sample (corner 0))) := by
  have e : ![high 0,high 1] = (high : Fin 2 → Mark 1) := by funext j;fin_cases j <;> rfl
  rw [e]
  apply edge_congr
  filter_upwards [σ.thin] with i hi
  rw [line_at]
  change Prism.sweep (σ.val i) high = bar₁ ((σ.val i).val (corner 0))
  rw [Prism.sweep_high hi]
  apply congrArg affine
  funext j
  fin_cases j
  · rfl
  · exact (σ.val i).based

theorem edge_zero (σ : Simplex a D P 1) : edgeClass σ = 0 := by
  have e := (prism_triangle σ (low 0) (low 1) (high 1)).symm.trans
    (prism_triangle σ (low 0) (high 0) (high 1))
  rw [prism_source,prism_target,prism_vertical,line_zero,add_zero] at e
  exact add_right_cancel (e.trans (zero_add _).symm)

theorem fill_one (v : Chains a D P 1) : ∃ z : Chains a D P 2, boundary 1 z = v := by
  let q := (boundary (a:=a) (D:=D) (P:=P) 1).range.mkQ
  have e : q v = (0 : Chains a D P 1 →ₗ[ℤ] EdgeGroup a D P) v := by
    apply on_support
    exact fun σ _ => edge_zero σ
  exact (Submodule.Quotient.mk_eq_zero _).mp e

end HaefligerThurston.ThinArray
