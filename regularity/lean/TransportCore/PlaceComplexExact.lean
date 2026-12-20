import TransportCore.PlaceComplexChain

/-!
# Reduced exactness detects the ordinary positive-degree homology

On the basepoint summand the contracting operator raises the degree by
one. The signs cancel in adjacent pairs without a parity split.
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear.Model
open Refinement

variable {M : Model} {n : ℕ}

def baseCone (M : Model) : M.A →+ M.A := Model.extend (fun n _ => gen (M.base (n+1)))

lemma baseCone_gen (x : M.obj n) : M.baseCone (gen x) = gen (M.base (n+1)) := extend_gen _ x

lemma baseCone_block {z : M.A} (h : z ∈ M.block n) : M.baseCone z ∈ M.block (n+1) := by
  apply map_of_span _ h
  rintro _ ⟨x,rfl⟩
  rw [baseCone_gen]
  exact gen_mem _

lemma baseCone_formula_gen (x : M.obj (n+1)) :
    M.d (M.baseCone (gen x)) + M.baseCone (M.d (gen x)) = gen x - M.clean (gen x) := by
  rw [baseCone_gen,d_succ,d_succ,map_sum,Fin.sum_univ_succ,clean_gen,red,sub_sub_cancel]
  simp only [M.base_pull,Fin.val_zero,pow_zero,one_smul,Fin.val_succ,pow_succ,mul_neg_one,
    neg_smul,Finset.sum_neg_distrib,map_zsmul,baseCone_gen,neg_add_cancel_right]

lemma baseCone_formula {z : M.A} (h : z ∈ M.block (n+1)) :
    M.d (M.baseCone z) + M.baseCone (M.d z) = z - M.clean z := by
  apply eq_of_span (f:=M.d.comp M.baseCone + M.baseCone.comp M.d)
    (g:=AddMonoidHom.id M.A - M.clean) _ h
  rintro _ ⟨x,rfl⟩
  exact baseCone_formula_gen x

lemma reduced_exact (h : Subsingleton (M.complex.H (n+1))) : M.Exact n := by
  intro v hv
  let z := M.insert (n+1) v
  have hz : z ∈ M.block (n+1) := insert_block v
  have hd : M.d z = 0 := by rw [show z = M.insert _ v from rfl,← insert_bd,hv,map_zero]
  have hc : M.d (M.clean z) = 0 := by rw [← clean_d,hd,map_zero]
  obtain ⟨w,hw,he⟩ := M.complex.fill (n+1) h (clean_block hz) hc
  change M.d w = M.clean z at he
  have e := baseCone_formula hz
  rw [hd,map_zero,add_zero] at e
  have hh := (M.block (n+2)).add_mem (baseCone_block hz) (M.grade_le _ hw)
  refine ⟨M.extract (n+2) (M.baseCone z+w),M.insert_injective _ ?_⟩
  rw [insert_bd,insert_extract hh,map_add,e,he,sub_add_cancel]

theorem exact_iff (M : Model) (n : ℕ) : M.Exact n ↔ Subsingleton (M.complex.H (n+1)) :=
  ⟨exact_reduced,reduced_exact⟩

end FiniteOrderTools.Placement.Linear.Model
