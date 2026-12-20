import ThinPlotAffine
import AffinePlotOne

/-!
# Integral chains on actual simultaneous smooth simplices

In degree one, the two oriented halves of the parameter square permit
a split by any binary mask. This identity holds before quotienting out
repeated vertices.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot Finsupp

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I} {n : ℕ}

abbrev Chains (a : Weight I) (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] (n : ℕ) := Simplex a D P n →₀ ℤ

def generator (σ : Simplex a D P n) : Chains a D P n := Finsupp.single σ 1

variable [ProperSpace D] [ProperSpace P]

def boundary (n : ℕ) : Chains a D P (n+1) →ₗ[ℤ] Chains a D P n :=
  linearCombination ℤ (fun σ => ∑ j : Fin (n+2), (-1:ℤ)^j.val • generator (σ.face j))

lemma boundary_generator (σ : Simplex a D P (n+1)) :
    boundary n (generator σ) = ∑ j : Fin (n+2), (-1:ℤ)^j.val • generator (σ.face j) := by
  rw [boundary,generator,linearCombination_single,one_smul]

lemma boundary_two (σ : Simplex a D P 2) :
    boundary 1 (generator σ) =
      generator (σ.face 0) - generator (σ.face 1) + generator (σ.face 2) := by
  rw [boundary_generator,Fin.sum_univ_three]
  norm_num [sub_eq_add_neg]

abbrev EdgeGroup (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [ProperSpace D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [ProperSpace P] :=
  Chains a D P 1 ⧸ (boundary (a:=a) (D:=D) (P:=P) 1).range

def edgeClass (σ : Simplex a D P 1) : EdgeGroup a D P :=
  (boundary 1).range.mkQ (generator σ)

lemma edge_triangle (σ : Simplex a D P 2) :
    edgeClass (σ.face 1) = edgeClass (σ.face 2) + edgeClass (σ.face 0) := by
  have e : (boundary 1).range.mkQ (boundary 1 (generator σ)) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,rfl⟩
  rw [boundary_two,map_add,map_sub] at e
  unfold edgeClass
  symm
  exact sub_eq_zero.mp (by rw [← e]; abel)

omit [ProperSpace D] [ProperSpace P] in
lemma fold_edge (σ : Plot (D × P) 1) (q : Point 1) :
    σ.pull ![q,q] = Plot.constant := by
  have e : ![q,q] = (fun _ : Fin 2 => q) := by funext i;fin_cases i <;> rfl
  apply Plot.ext
  intro t
  rw [e,Plot.pull_apply,constant_value]
  have he : bary (fun _ : Fin 2 => q) t = q := Subtype.ext (mix_const q.val t)
  rw [he,mul_inv_cancel]

def splitTriangle (S : Set I) (σ : Simplex a D P 1) :=
  Simplex.combine S (σ.pull ![corner 0,corner 1,corner 1]) (σ.pull ![corner 0,corner 0,corner 1])

lemma split_faces (S : Set I) (σ : Simplex a D P 1) :
    (splitTriangle S σ).face 0 = Simplex.mask Sᶜ σ ∧
    (splitTriangle S σ).face 1 = σ ∧ (splitTriangle S σ).face 2 = Simplex.mask S σ := by
  have h (i : I) :
      ((splitTriangle S σ).val i).face 0 = (Simplex.mask Sᶜ σ).val i ∧
      ((splitTriangle S σ).val i).face 1 = σ.val i ∧
      ((splitTriangle S σ).val i).face 2 = (Simplex.mask S σ).val i := by
    rw [splitTriangle]
    by_cases hi : i ∈ S
    · rw [Simplex.combine_mem hi,Simplex.mask_out (show i ∉ Sᶜ from fun h => h hi),
        Simplex.mask_mem hi]
      have e := faces_triangle (σ.val i) (corner 0) (corner 1) (corner 1)
      rwa [fold_edge,pull1] at e
    · rw [Simplex.combine_out hi,Simplex.mask_mem (show i ∈ Sᶜ from hi),Simplex.mask_out hi]
      have e := faces_triangle (σ.val i) (corner 0) (corner 0) (corner 1)
      rwa [pull1,fold_edge] at e
  exact ⟨Simplex.ext (fun i => (h i).1),Simplex.ext (fun i => (h i).2.1),
    Simplex.ext (fun i => (h i).2.2)⟩

lemma edge_split (S : Set I) (σ : Simplex a D P 1) :
    edgeClass σ = edgeClass (Simplex.mask S σ) + edgeClass (Simplex.mask Sᶜ σ) := by
  obtain ⟨e,f,g⟩ := split_faces S σ
  have h := edge_triangle (splitTriangle S σ)
  rwa [e,f,g] at h

end HaefligerThurston.ThinArray
