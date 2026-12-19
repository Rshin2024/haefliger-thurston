import CellsSO

/-! The rank-five instance in the framed Haefliger space. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric

variable {Y P Q : Type} [TopologicalSpace Y] [TopologicalSpace P] [TopologicalSpace Q]
    {j n : ℕ}

private lemma line_norm (x : Fin 1 → ℝ) : ‖x‖ = |x 0| := by
  rw [← Real.norm_eq_abs]
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr ?_) (norm_le_pi_norm x 0)
  intro i
  rw [Subsingleton.elim i 0]

def minus : Skin 1 :=
  ⟨fun _ => -1,by rw [mem_sphere_zero_iff_norm,line_norm]; simp⟩

def plus : Skin 1 :=
  ⟨fun _ => 1,by rw [mem_sphere_zero_iff_norm,line_norm]; simp⟩

lemma finite_ends : Finite (Skin 1) := by
  let f : Bool → Skin 1 := fun b => if b then plus else minus
  apply Finite.of_surjective f
  intro z
  have ht := mem_sphere_zero_iff_norm.mp z.property
  rw [line_norm] at ht
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp ht with e | e
  · exact ⟨true,Subtype.ext (funext fun i =>
      (e.symm.trans (congrArg z.val (Subsingleton.elim 0 i))))⟩
  · exact ⟨false,Subtype.ext (funext fun i =>
      (e.symm.trans (congrArg z.val (Subsingleton.elim 0 i))))⟩

def along : C(I,Cell 1) :=
  ⟨fun t => ⟨fun _ => 2*t.val-1,by
    rw [mem_closedBall_zero_iff,line_norm,abs_le]
    constructor <;> linarith [t.property.1,t.property.2]⟩, by fun_prop⟩

theorem contract (family : FamilyFills Y P 1) (f g : C(P,Y)) : f.Homotopic g := by
  classical
  let := finite_ends
  let _ : DiscreteTopology (Skin 1) := by infer_instance
  let pick : Skin 1 → C(P,Y) := fun z => if z.val 0 = -1 then f else g
  let a : C(Skin 1 × P,Y) :=
    ⟨fun z => pick z.1 z.2,continuous_prod_of_discrete_left.mpr fun t => (pick t).continuous⟩
  obtain ⟨h,e⟩ := family a
  have e₀ : along 0 = inc 1 minus :=
    Subtype.ext (funext fun i => show 2*(0:ℝ)-1 = -1 by norm_num)
  have e₁ : along 1 = inc 1 plus :=
    Subtype.ext (funext fun i => show 2*(1:ℝ)-1 = 1 by norm_num)
  refine ⟨{
    toFun := fun z => h (along z.1,z.2)
    continuous_toFun := by fun_prop
    map_zero_left := ?_
    map_one_left := ?_ }⟩
  · intro p
    dsimp only
    rw [e₀,e]
    have ep : pick minus = f := ite_eq_left rfl
    exact ContinuousMap.congr_fun ep p
  intro p
  dsimp only
  rw [e₁,e]
  have ep : pick plus = g := ite_eq_right (show (1:ℝ) ≠ -1 by norm_num)
  exact ContinuousMap.congr_fun ep p

open Geometric LoopComparison

theorem so_homotopic {d : ℕ} {y : Y} (h : Through y d)
    (hn : 0 < n) (hd : dimension n ≤ d) (f g : C(SO n,Y)) :
    f.Homotopic g :=
  contract ((rotations h n hn).2 1 (by decide) (by omega)) f g

theorem through_five (h : SmoothConjecture) (n : ℕ) (hn : 0 < n) (bound : n ≤ 5)
    (f : C(SO n,Framed n)) : f.Homotopic (ContinuousMap.const _ (basepoint n)) := by
  have le : dimension n ≤ 2*n := by nlinarith [twice_dim n]
  exact so_homotopic (h n hn) hn le f _

end HaefligerThurston.Cells
