import PathsPosResult
import PathsPosMarks

/-! Combining finite position splittings on individual horizontal keys. -/

noncomputable section
namespace HaefligerThurston.Paths.Pos
open Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

variable {I M : Type} [AddCommGroup M] {P Q : I → M → Prop} {F : ℕ}

def named (P : I → M → Prop) (x : I →₀ M) := ∃ i a, P i a ∧ single i a=x

def rename (i : I) : (M →₀ ℤ) →+ (I →₀ M) →₀ ℤ := liftAddHom fun m => singleAddHom (single i m)

lemma rename_one (i : I) (m : M) (k : ℤ) : rename i (single m k) = single (single i m) k :=
  liftAddHom_apply_single _ _ _

lemma rename_linear (i : I) (x : M →₀ ℤ) : linear _ (rename i x) = single i (linear M x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add m k v _ _ ih =>
    rw [map_add,map_add,ih,rename_one,linear_one,map_add,linear_one,Finsupp.single_add,
      Finsupp.smul_single]

lemma rename_price {i : I} {x : M →₀ ℤ} (e : Terms (unit (Q i)) F x) :
    Terms (unit (named Q)) F (rename i x) := by
  apply e.change
  rintro _ ⟨m,h,rfl⟩
  rw [rename_one]
  exact ⟨_,⟨_,_,h,rfl⟩,rfl⟩

lemma Splits.columns (a : ∀ i, Splits (P i) (Q i) F) : Splits (named P) (named Q) F := by
  intro S p
  let s (i : I) := (S.image (fun x => x i)).filter (P i)
  choose f h using fun i => a i (s i) (fun _ e => (Finset.mem_filter.mp e).2)
  refine ⟨liftAddHom (fun i => (rename i).comp (f i)),?_⟩
  intro x hx
  obtain ⟨i,m,b,rfl⟩ := p x hx
  have e : m ∈ s i := Finset.mem_filter.mpr
    ⟨Finset.mem_image.mpr ⟨_,hx,Finsupp.single_eq_same⟩,b⟩
  rw [liftAddHom_apply_single,AddMonoidHom.comp_apply,rename_linear,(h i m e).1]
  exact ⟨rfl,rename_price (h i m e).2⟩

lemma Splits.where_true {A : Type} [AddCommGroup A] {P Q : A → Prop}
    (a : Splits P Q F) (B : Prop) :
    Splits (fun x => B ∧ P x) (fun x => B ∧ Q x) F := by
  by_cases b : B
  · exact a.change (fun _ e => e.2) (fun _ e => ⟨b,e⟩) le_rfl
  intro S e
  exact ⟨0,fun z h => (b (e z h).1).elim⟩

end HaefligerThurston.Paths.Pos
