import TransportCore.PathsSquare

/-! The nonnegative grading of left module columns. -/

noncomputable section
namespace FiniteOrderTools.Paths.Left
open Wall Refinement Finsupp
variable {A M I : Type} [Ring A] [AddCommGroup M] {D : DGA A}
  {L : Shape D} (W : Left L M) {h : I → ℕ} {n k : ℕ}

lemma attach_grade {a : I →₀ A} {z : M}
    (ha : a ∈ graded L h n) (hz : z ∈ W.grade k) :
    W.attach a z ∈ W.totalGrade h (n+k) := by
  refine each_mem (v:=a) (W.atCoeff z) ?_
  intro i hi
  obtain ⟨u,e⟩ := degree_entry ha i hi
  rw [W.atCoeff_single]
  exact W.single_grade (by omega) (W.product e hz)

lemma row_zero (X : Matrix L h) (i : I) (e : h i = 0) : X.row i = 0 :=
  low_zero (h:=h) (by rw [← e];exact X.small i)

lemma run_one_grade (X : Matrix L h) (i : I) {z : M} (hz : z ∈ W.grade k) :
    W.run X (single i z) ∈ W.totalGrade h (h i+k-1) := by
  rw [W.run_single]
  apply AddSubgroup.add_mem
  · cases k with
    | zero => rw [W.bottom hz,map_zero,single_zero];exact AddSubgroup.zero_mem _
    | succ k => exact W.single_grade (by omega) (sign_mem _ (W.down hz))
  · by_cases e : h i = 0
    · rw [row_zero X i e,map_zero,AddMonoidHom.zero_apply];exact AddSubgroup.zero_mem _
    · rw [show h i+k-1=h i-1+k by omega]
      exact W.attach_grade (X.homogeneous i) hz

theorem run_grade (X : Matrix L h) {v : I →₀ M} (hv : v ∈ W.totalGrade h n) :
    W.run X v ∈ W.totalGrade h (n-1) := by
  apply each_mem
  intro i hi
  obtain ⟨u,e⟩ := W.entry hv i hi
  have he := W.run_one_grade X i e
  rwa [Nat.add_sub_of_le u] at he

theorem run_bottom (X : Matrix L h) {v : I →₀ M} (hv : v ∈ W.totalGrade h 0) :
    W.run X v = 0 := by
  apply each_eq (W.run X) 0
  intro i hi
  obtain ⟨u,e⟩ := W.entry hv i hi
  rw [Nat.zero_sub] at e
  rw [W.run_single,row_zero X i (by omega),W.bottom e,map_zero,map_zero,
    AddMonoidHom.zero_apply,single_zero,zero_add,AddMonoidHom.zero_apply]

end FiniteOrderTools.Paths.Left
