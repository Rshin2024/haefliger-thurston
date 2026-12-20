import TransportCore.WallTuples

/-! A genuine integral basis for the augmentation ideal of the normalized
tuple algebra. Degree-zero labels stand for a vertex minus the unit. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


open Finsupp FiniteOrderTools.Wall
open scoped Classical

variable {G : Type} [Monoid G]

def Active (l : List G) := l ≠ [] ∧ ¬ Degenerate l ∧ l ≠ [1]

abbrev Label (G : Type) [Monoid G] := {l : List G // Active l}

def select (l : List G) : Label G →₀ ℤ :=
  if h : Active l then single ⟨l,h⟩ 1 else 0

def coords (G : Type) [Monoid G] : Normal G →+ (Label G →₀ ℤ) :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift select) (by
    have k : degenerateChains G ≤ (FreeAbelianGroup.lift select).ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨l,h,rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      rw [word,FreeAbelianGroup.lift_apply_of]
      exact dite_eq_right (fun t => t.2.1 h)
    apply (AddSubgroup.closure_le _).mpr
    rintro z (rfl|h)
    · apply AddMonoidHom.mem_ker.mpr
      rw [word,FreeAbelianGroup.lift_apply_of]
      exact dite_eq_right (fun t => t.1 rfl)
    · exact k h)

lemma coords_simplex (l : List G) : coords G (simplex l) = select l :=
  FreeAbelianGroup.lift_apply_of select _

lemma coords_one : coords G 1 = 0 := by
  change coords G (simplex [1]) = 0
  rw [coords_simplex]
  exact dite_eq_right (fun t => t.2.2 rfl)

def basisTerm (u : Label G) := (ringData G).center (simplex u.val)

lemma coef_on_label (u : Label G) :
    coords G (basisTerm u) = single u (1:ℤ) := by
  rw [basisTerm,DGA.center_eq,map_sub,map_zsmul,coords_one,smul_zero,sub_zero,coords_simplex]
  exact dite_eq_left u.property

lemma recover_gen (l : List G) :
    linearCombination ℤ basisTerm (coords G (simplex l)) = (ringData G).center (simplex l) := by
  rw [coords_simplex,select]
  split
  · rw [linearCombination_single,one_smul]
    rfl
  · rename_i h
    rw [map_zero]
    by_cases a : l=[]
    · rw [a,simplex_nil,map_zero]
    by_cases k : Degenerate l
    · rw [simplex_degenerate k,map_zero]
    have t : l = [1] := Classical.byContradiction fun e => h ⟨a,k,e⟩
    rw [t]
    exact (DGA.center_one _).symm

lemma recover_all (a : Normal G) :
    linearCombination ℤ basisTerm (coords G a) = (ringData G).center a := by
  induction a using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init _ _ => exact recover_gen _

def basis (G : Type) [Monoid G] : Wall.Basis (Label G) (ringData G) where
  gen := basisTerm
  coeff := coords G
  proj := coef_on_label
  reduced _ := DGA.e_center _ _
  coeff_one := coords_one
  recover := recover_all

end FiniteOrderTools.Refinement.Tuples
