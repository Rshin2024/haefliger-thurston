import WallCentralCuts

/-! An operator chosen by the first vertex need not commute with
faces. It still defines an additive operation on normalized chains. -/
noncomputable section
namespace HaefligerThurston.Refinement.Tuples
variable {X Y Z V : Type} {n m k : ℕ}

variable [AddCommGroup V] {A : Type} [AddCommGroup A]

def headValue (f : X → Normal X →+ V) : List X → V
  | [] => 0
  | u::us => f u (simplex (u::us))

lemma head_degenerate (f : X → Normal X →+ V) {l : List X} (h : Degenerate l) :
    headValue f l = 0 := by
  cases l with
  | nil => rfl
  | cons u us => rw [headValue,simplex_degenerate h,map_zero]

def byHead (f : X → Normal X →+ V) : Normal X →+ V :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (headValue f)) (by
    have z : degenerateChains X ≤ (FreeAbelianGroup.lift (headValue f)).ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨l,e,rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      rw [word,FreeAbelianGroup.lift_apply_of,head_degenerate _ e]
    apply (AddSubgroup.closure_le _).mpr
    rintro w (rfl|h)
    · apply AddMonoidHom.mem_ker.mpr
      rw [word,FreeAbelianGroup.lift_apply_of,headValue]
    · exact z h)

lemma byHead_value (f : X → Normal X →+ V) (u : X) (us : List X) :
    byHead f (simplex (u::us)) = f u (simplex (u::us)) :=
  FreeAbelianGroup.lift_apply_of (headValue f) _

lemma ext_entries {g h : Normal X →+ V}
    (e : ∀ u us, g (simplex (u::us)) = h (simplex (u::us))) : g = h := by
  apply AddMonoidHom.ext
  intro t
  induction t using normal_induction with
  | zero => rw [map_zero,map_zero]
  | neg _ ih => rw [map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik]
  | init u us => exact e _ _

def withHead (f : X → A →+ Normal X →+ V) : A →+ Normal X →+ V where
  toFun a := byHead (fun u => f u a)
  map_zero' := by
    apply ext_entries
    intro u us
    rw [byHead_value,map_zero,AddMonoidHom.zero_apply]
  map_add' a b := by
    apply ext_entries
    intro u us
    rw [AddMonoidHom.add_apply,byHead_value,byHead_value,byHead_value,map_add,
      AddMonoidHom.add_apply]

lemma withHead_value (f : X → A →+ Normal X →+ V) (a : A) (u : X) (us : List X) :
    withHead f a (simplex (u::us)) = f u a (simplex (u::us)) :=
  byHead_value (fun u => f u a) _ _

end HaefligerThurston.Refinement.Tuples
