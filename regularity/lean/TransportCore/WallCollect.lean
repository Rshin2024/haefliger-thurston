import TransportCore.WallComparison
import TransportCore.WallCarry

/-! Collect the degreewise projection homotopy as a single additive operator. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z : Type} {V : Type} [AddCommGroup V] {n m k : ℕ}


def collect (f : ℕ → Normal X →+ V) : Normal X →+ V :=
  QuotientAddGroup.lift _
    (FreeAbelianGroup.lift (fun l => f (l.length-1) (simplex l))) (by
      have a : degenerateChains X ≤ (FreeAbelianGroup.lift
          (fun l => f (l.length-1) (simplex l))).ker := by
        apply (AddSubgroup.closure_le _).mpr
        rintro _ ⟨l,e,rfl⟩
        apply AddMonoidHom.mem_ker.mpr
        simp only [word,FreeAbelianGroup.lift_apply_of,simplex_degenerate e,map_zero]
      apply (AddSubgroup.closure_le _).mpr
      rintro w (rfl|h)
      · apply AddMonoidHom.mem_ker.mpr
        simp only [word,FreeAbelianGroup.lift_apply_of,simplex_nil,map_zero]
      · exact a h)

lemma collect_simplex (f : ℕ → Normal X →+ V) (l : List X) :
    collect f (simplex l) = f (l.length-1) (simplex l) :=
  FreeAbelianGroup.lift_apply_of _ _

lemma collect_degree (f : ℕ → Normal X →+ V) {a : Normal X} (h : a ∈ level X n) :
    collect f a = f n a := by
  apply eq_of_span _ h
  rintro x ⟨l,e,_,rfl⟩
  rw [collect_simplex,e,Nat.add_sub_cancel]

namespace Projector
variable (F : Projector X)

def K := collect (fun n => F.correct (n+1))

lemma K_val {a : Normal X} (h : a ∈ level X n) :
    F.K a = F.correct (n+1) a := collect_degree _ h

lemma K_equation {a : Normal X} (h : a ∈ level X n) :
    d _ (F.K a) + F.K (d X a) = a - F.p a := by
  rw [K_val _ h]
  cases n with
  | zero =>
    have e := F.correct_boundary h
    rw [d_bottom h,map_zero] at e ⊢
    exact e
  | succ n => rw [K_val _ (d_level h),F.correct_boundary h]

theorem K_equation_all (a : Normal X) :
    d _ (F.K a) + F.K (d X a) = a - F.p a := by
  induction a using normal_induction with
  | zero => simp
  | init x xs => exact F.K_equation (gen_degree x xs)
  | neg _ ih => simp only [map_neg,←neg_add,ih,neg_sub_neg,neg_sub]
  | add _ _ ih ik => simp only [map_add,add_add_add_comm (d _ _) (d _ _),ih,ik,sub_add_sub_comm]

lemma K_pointwise (a : Normal X) : F.K (F.p a) = 0 := by
  induction a using normal_induction with
  | zero => simp
  | init x xs => rw [K_val _ (F.deg (gen_degree x xs)),F.correct_fixed (F.fixed_map _)]
  | neg _ ih => rw [map_neg,map_neg,ih,neg_zero]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,zero_add]

lemma K_off {a : Normal X} (u : a ∈ F.fixed) : F.K a = 0 :=
  (congrArg F.K (fixed_iff.mp u)).symm.trans (F.K_pointwise a)

end Projector
end FiniteOrderTools.Refinement.Tuples
