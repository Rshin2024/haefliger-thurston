import HigherRealTorusAction

/-! Periodicity of normalized logarithms, actual faces and all
differential substitutions. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Prefix.Phase Evaluation

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] {D n : ℕ}

def Field (X : Vec ι J) := ∀ i, IsPer (X i)

namespace IsPer
variable {f : R ι J} {X : Vec ι J}

lemma op (h : IsPer f) (hX : Field X) (n : ℕ) :
    IsPer (Evaluation.op (chart ι J) X n f) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [op_succ,act]
    exact sum _ (fun i _ => (hX i).mul (ih.diff _))

lemma partials (h : IsPer f) (l : List ι) :
    IsPer (Evaluation.partials (chart ι J) l f) := by
  induction l with
  | nil => exact h
  | cons _ _ i => exact i.diff _

lemma product (s : Finset I) {f : I → R ι J} (h : ∀ i ∈ s, IsPer (f i)) :
    IsPer (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty];exact one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi];exact (h i (Finset.mem_insert_self ..)).mul
      (ih (fun _ he => h _ (Finset.mem_insert_of_mem he)))

end IsPer

namespace Field
variable {U V : Vec ι J}

lemma regular (h : Field U) (p : Data ι J) :
    Prefix.Torus.Regular (vector ((atData p).hom ∘ U)) := vector_per U h p

lemma nonlinear (h : Field U) (z : R ι J) (hz : IsPer z) (n : ℕ) :
    Field (Evaluation.nonlinear (chart ι J) z n U) := by
  intro i
  apply IsPer.sum
  intro k _
  rw [op_succ_right,act_coord]
  exact (hz.pow k).mul (((h i).op h _).smul _)

lemma log (h : Field U) (z : R ι J) (hz : IsPer z) (n m : ℕ) :
    Field (Evaluation.log (chart ι J) z n U m) := by
  induction m with
  | zero => exact fun _ => IsPer.zero
  | succ m i => exact fun j => (hz.mul (i.nonlinear z hz n j)).sub (h j)

lemma normal (h : Field U) (D n : ℕ) : Field (normalize D n U) :=
  h.log _ ((IsPer.time ι J).pow D) _ _

lemma face (h : Field U) (k : Field V) (D : ℕ) : Field (TorusCalc.face D U V h) := by
  intro i
  apply (k i).add
  intro p v x
  let F := (change (translate D V) p).fn
  have e : F (v.val+x) = v.val + F x := by
    unfold F
    rw [translate_value,translate_value,(k.regular p).per v,add_assoc]
  change ((U i).val p).val (F _) = ((U i).val p).val (F x)
  rw [e,h i p v (F x)]

end Field

def evalP (v : I → R ι J) : DiffMap (TorusJets.PD ι I) (chart ι J) :=
  Poly.extend (substitute (fixed ι J) v) (time_flat ι J)

open Polynomial
attribute [local instance] TorusJets.coeffRing
variable {v : I → R ι J}

lemma evalP_C (v : I → R ι J) (p : TorusJets.A ι I) :
    (evalP v).hom (C p) = (substitute (fixed ι J) v).hom p := Poly.extend_C _ _ _

lemma evalP_X (v : I → R ι J) : (evalP v).hom X = time ι J := Poly.extend_X _ _

lemma evalJet_per (h : ∀ i, IsPer (v i)) {f : TorusJets.A ι I}
    (hf : TorusJets.Fixed (standard ι) f) :
    IsPer ((substitute (fixed ι J) v).hom f) := by
  rw [f.as_sum,map_sum]
  apply IsPer.sum
  intro m _
  rw [MvPolynomial.monomial_eq, map_mul, substitute_C]
  apply IsPer.mul (fun _ => (TorusJets.fixed_iff _).mp hf m)
  rw [Finsupp.prod,map_prod]
  apply IsPer.product
  intro i _
  rw [map_pow,substitute_X]
  exact ((h i.1).partials _).pow _

lemma evalP_per (h : ∀ i, IsPer (v i)) {f : TorusJets.Coeff ι I}
    (hf : TorusJets.Per (standard ι) f) : IsPer ((evalP v).hom f) := by
  rw [f.as_sum_support_C_mul_X_pow,map_sum]
  apply IsPer.sum
  intro i _
  rw [map_mul,map_pow,evalP_C,evalP_X]
  exact (evalJet_per h ((TorusJets.per_iff _).mp hf i)).mul ((IsPer.time _ _).pow i)

end HaefligerThurston.TorusCalc
