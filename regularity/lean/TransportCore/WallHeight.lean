import TransportCore.WallGrading

/-! Total degrees including the suspension of every bar input. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}


open FiniteOrderTools.Refinement
variable {D : DGA A} {L : Shape D} {B : Basis I D} {n m k : ℕ}

namespace Grading
variable (J : Grading B L) {a : A} {v : Bar I A}


def height : List I → ℕ
  | [] => 0
  | i::l => J.wt i + 1 + height l

@[simp] lemma height_nil : J.height [] = 0 := rfl
@[simp] lemma height_cons (i : I) (l : List I) :
    J.height (i::l) = J.wt i + 1 + J.height l := rfl

@[simp] lemma bottom_iff {l : List I} : J.height l = 0 ↔ l = [] := by
  cases l <;> simp

lemma single_gr (l : List I) (x : a ∈ L.grade k) :
    single l a ∈ graded L J.height (J.height l+k) :=
  single_degree L _ (rfl) x

lemma empty_gr (x : a ∈ L.grade k) : empty I a ∈ graded L J.height k :=
  single_degree L _ (Nat.zero_add _) x

lemma prefix_gr (i : I) (y : v ∈ graded L J.height n) :
    prefixSlot i v ∈ graded L J.height (J.wt i+1+n) := by
  apply column_mem
  intro l hl
  obtain ⟨h,w⟩ := degree_entry y _ hl
  rw [prefix_one]
  exact single_degree L _ (by rw [height_cons];omega) w

lemma put_gr (x : a ∈ L.grade k) (y : v ∈ graded L J.height n) :
    B.put a v ∈ graded L J.height (k+1+n) := by
  let f : (I →₀ ℤ) →+ Bar I A :=
    (AddMonoidHom.eval v).comp (linearCombination ℤ (fun i => prefixSlot (A:=A) i)).toAddMonoidHom
  change f (B.coeff a) ∈ _
  apply column_mem
  intro i hi
  rw [←J.coord x i hi]
  unfold f
  rw [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,
    linearCombination_single]
  change (B.coeff a) i • prefixSlot i v ∈ _
  exact AddSubgroup.zsmul_mem _ (J.prefix_gr i y) _

lemma front_gr (x : a ∈ L.grade k) (l : List I) {u : A} (y : u ∈ L.grade n) :
    B.front a (single l u) ∈ graded L J.height (k+(J.height l+n)) := by
  cases l with
  | nil =>
    change B.front a (empty I u) ∈ _
    rw [Basis.front_empty,height_nil,zero_add]
    exact J.empty_gr (L.mul (L.symm x) y)
  | cons i l =>
    rw [Basis.front_cons,height_cons,show k+(J.wt i+1+J.height l+n)=k+J.wt i+1+(J.height l+n) by omega]
    exact J.put_gr (L.mul x (J.gen i)) (J.single_gr _ y)

end Grading
end FiniteOrderTools.Wall
