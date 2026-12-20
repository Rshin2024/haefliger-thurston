import TransportCore.WallControl

/-! A contraction on the complement of the staircase image, calculated
one dimension at a time. No arbitrary choice of a primitive is used. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


def firstCone (F : Normal X →+ Normal X) : List X → Normal X
  | [] => 0
  | x::xs => cone x (F (simplex (x::xs)))

def conify (F : Normal X →+ Normal X) : Normal X →+ Normal X :=
  QuotientAddGroup.lift _ (FreeAbelianGroup.lift (firstCone F)) (by
    have dg : degenerateChains X ≤ (FreeAbelianGroup.lift (firstCone F)).ker := by
      apply (AddSubgroup.closure_le _).mpr
      rintro _ ⟨l,h,rfl⟩
      apply AddMonoidHom.mem_ker.mpr
      rw [word,FreeAbelianGroup.lift_apply_of]
      cases l with
      | nil => rfl
      | cons x xs => rw [firstCone,simplex_degenerate h,map_zero,map_zero]
    apply (AddSubgroup.closure_le _).mpr
    rintro v (rfl|h)
    · exact AddMonoidHom.mem_ker.mpr (FreeAbelianGroup.lift_apply_of (firstCone F) [])
    · exact dg h)

lemma conify_gen (F : Normal X →+ Normal X) (x : X) (xs : List X) :
    conify F (simplex (x::xs)) = cone x (F (simplex (x::xs))) :=
  FreeAbelianGroup.lift_apply_of (firstCone F) _

lemma eps_conify (F : Normal X →+ Normal X) (z : Normal X) : eps X (conify F z) = 0 := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih ik => simp [ih,ik]
  | init x xs => rw [conify_gen,eps_cone]

lemma conify_contraction (F : Normal X →+ Normal X) (z : Normal X)
    (a : ∀ w ∈ level X n, d X (F w) = 0)
    (b : ∀ w, eps X (F w) = 0)
    (h : z ∈ level X n) : d X (conify F z) = F z := by
  induction h using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih => simp only [map_neg,ih]
  | add _ _ _ _ ih ik => simp only [map_add,ih,ik]
  | mem _ h =>
    obtain ⟨l,e,_,rfl⟩ := h
    cases l with
    | nil => simp
    | cons x xs =>
      rw [conify_gen,d_cone,a _ (simplex_grade e),b,map_zero,map_zero,sub_zero,sub_zero]

lemma conify_grade (F : Normal X →+ Normal X) {S : Set X}
    (u : ∀ w ∈ supported S n, F w ∈ supported S n)
    {z : Normal X} (h : z ∈ supported S n) : conify F z ∈ supported S (n+1) := by
  apply map_of_span _ h
  rintro _ ⟨l,e,k,rfl⟩
  cases l with
  | nil => simp
  | cons x xs =>
    rw [conify_gen]
    exact cone_supported (k x (List.mem_cons_self ..))
      (u _ (AddSubgroup.subset_closure ⟨_,e,k,rfl⟩))

end FiniteOrderTools.Refinement.Tuples
