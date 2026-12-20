import PrefixJetNominal
/-!
# A faithful operator model of the nominal BCH multiplication

The exponential acts by pullbacks. The composition order of the
operators is therefore the reverse of the BCH product order.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded
open Smooth Polynomial Finset Torus IsNilpotent
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n m : ℕ}
    {H : ℝ} {J K : Jet ι}

lemma model_coeff (n : ℕ) (J : Jet ι) (j : ℕ) (hj : j < n+1) (i : ι) :
    (model (n+2) J i).coeff j = component (J (j+1)) i := by
  simp only [model,finsetSum_coeff,coeff_C_mul_X_pow,sum_ite_eq,mem_range]
  exact ite_eq_left (by omega)

abbrev flatTime (ι : Type) [Fintype ι] [DecidableEq ι] :
    Evaluation.Flat (realChart ι) X := Evaluation.Poly.flat _

abbrev End (ι : Type) [Fintype ι] (m : ℕ) := Evaluation.End (X : (Fun ι)[X]) (m+2)

def operator (m : ℕ) (V : TimeField ι) : End ι m := Evaluation.scaled (flatTime ι) (m+2) V
def code (m : ℕ) (J : Jet ι) : End ι m := exp (-operator m (model (m+2) J))

lemma operator_eq {U V : TimeField ι}
    (h : ∀ i j, j < m+1 → (U i).coeff j = (V i).coeff j) :
    operator m U = operator m V := by
  apply Evaluation.rep_close (flatTime ι)
  intro i
  apply Evaluation.Cong.gain
  rw [Evaluation.Cong,X_pow_dvd_iff]
  intro j hj;rw [coeff_sub,h i j hj,sub_self]

lemma operator_model (e : m ≤ n) (J : Jet ι) :
    operator m (model (n+2) J) = operator m (model (m+2) J) := by
  apply operator_eq
  intro i j hj
  rw [model_coeff n J j (by omega),model_coeff m J j hj]

lemma operator_grades (e : m ≤ n) (U : TimeField ι) (u : Nominal H (n+2) (grades (n+2) U)) :
    operator m (model (m+2) (grades (n+2) U)) = operator m U := by
  apply operator_eq
  intro i j hj
  rw [model_coeff _ _ _ hj]
  apply Subtype.ext;funext x
  change value x (component (grades (n+2) U (j+1)) i) = value x ((U i).coeff j)
  rw [component_apply (u.regular _),grades,ite_eq_left (mem_Ico.mpr (by omega))]
  rfl

lemma code_equal (e : ∀ a ∈ Ico 1 (m+2), J a = K a) : code m J = code m K := by
  unfold code
  apply congrArg (fun a : End ι m => exp (-a))
  apply operator_eq
  intro i j hj
  rw [model_coeff m J j hj,model_coeff m K j hj,e _ (mem_Ico.mpr (by omega))]

lemma code_injective (u : Nominal H (m+2) J) (v : Nominal H (m+2) K)
    (h : code m J = code m K) : J = K := by
  have he := Evaluation.scaled_faithful (n:=m+2) (flatTime ι) isRegular_X.left
    (model (m+2) J) (model (m+2) K) h
  funext a
  by_cases ha : a ∈ Ico 1 (m+2)
  · rw [mem_Ico] at ha
    funext x;ext i
    have q := Evaluation.Cong.cancel (n:=m+1) isRegular_X.left (he i)
    have hx := X_pow_dvd_iff.mp q (a-1) (by omega)
    rw [coeff_sub,sub_eq_zero,model_coeff _ _ _ (by omega),model_coeff _ _ _ (by omega),
      Nat.sub_add_cancel ha.1] at hx
    exact ((component_apply (u.regular a) i x).symm.trans (congrArg (value x) hx)).trans
      (component_apply (v.regular a) i x)
  · rw [u.outside a ha,v.outside a ha]

lemma code_product (e : m ≤ n) (hH : 1 ≤ H)
    (u : Nominal H (n+2) J) (v : Nominal H (n+2) K) :
    code m (bch n J K) = code m K * code m J := by
  have hu := Nominal.mul hH u v
  let U := model (n+2) J
  let V := model (n+2) K
  let M := Evaluation.merge (realChart ι) X (Hopf.Dynkin.polynomial (n+2)) U V
  change Nominal _ _ (grades (n+2) M) at hu
  rw [code,bch,operator_grades e M hu,code,code,←operator_model e K,←operator_model e J]
  exact (Evaluation.reverse_bch ((Hopf.Dynkin.certificate (n+2)).down
    (show m+2≤n+2 by omega)) (flatTime ι) U V).symm

lemma code_zero (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) :
    code m (0:Jet ι) = 1 := by
  have h : operator m (model (m+2) (0:Jet ι)) = operator m 0 := by
    apply operator_eq;intro i j hj
    rw [model_coeff _ _ _ hj,Pi.zero_apply,Pi.zero_apply,Polynomial.coeff_zero]
    apply Subtype.ext;funext x;exact component_apply (Regular.zero ι) i x
  rw [code,h,operator,Evaluation.scaled,smul_zero,Evaluation.rep_zero,neg_zero,exp_zero]

lemma operator_neg (u : Nominal H (m+2) J) :
    operator m (model (m+2) (-J)) = -operator m (model (m+2) J) := by
  have e : operator m (model (m+2) (-J)) = operator m ((-1:ℚ) • model (m+2) J) := by
    apply operator_eq;intro i j hj
    rw [model_coeff _ _ _ hj,Pi.smul_apply,coeff_smul,model_coeff _ _ _ hj,neg_one_smul]
    apply Subtype.ext;funext x
    change value x (component ((-J) (j+1)) i) = value x (-component (J (j+1)) i)
    rw [component_apply (u.neg.regular _),map_neg,component_apply (u.regular _)]
    rfl
  rw [e,operator,Evaluation.scaled_rat]
  exact neg_one_smul ℚ (operator m (model (m+2) J))

lemma code_negative (u : Nominal H (m+2) J) : code m J * code m (-J) = 1 := by
  rw [code,code,operator_neg u,neg_neg]
  exact exp_neg_mul_exp_self ⟨m+2,Evaluation.scaled_nil (flatTime ι) (m+2) _⟩

end HaefligerThurston.Prefix.Graded
