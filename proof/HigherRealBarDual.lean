import HigherRealBarNil
import HigherRealBarComparison

/-!
# Invariant cochains and the dual of the inhomogeneous bar complex

We verify the dictionary on the actual group homology chains over an
arbitrary commutative ring. Partial products turn edges into vertices.
-/

noncomputable section
namespace HaefligerThurston.Homogeneous
open IntegralBar Finsupp

variable {G A R : Type} [Group G] [AddCommGroup A] [CommRing R] [Module R A] {n : ℕ}

def edges (v : Vec G (n+1)) : Vec G n := fun i => (v i.castSucc)⁻¹ * v i.succ

lemma edges_L (g : G) (v : Vec G (n+1)) : edges (L g ∘ v) = edges v := by
  ext i; simp [edges,L,mul_assoc]

lemma edges_prod (x : Vec G n) : edges (Fin.partialProd x) = x :=
  funext fun i => Fin.partialProd_right_inv x i

lemma prod_edges (v : Vec G (n+1)) : L (v 0) ∘ Fin.partialProd (edges v) = v :=
  Fin.partialProd_left_inv v

def evaluate (R : Type) [CommRing R] [Module R A] (f : C G A (n+1)) :
    Chains R G n →ₗ[R] A :=
  linearCombination R (fun x : Vec G n => f (Fin.partialProd x))

def cochain (q : Chains R G n →ₗ[R] A) : C G A (n+1) :=
  fun v => q (gen R (edges v))

lemma cochain_inv (q : Chains R G n →ₗ[R] A) : Inv (cochain q) := by
  intro g; ext v; rw [pull_apply,cochain,edges_L]; rfl

lemma eval_gen (f : C G A (n+1)) (x : Vec G n) :
    evaluate R f (gen R x) = f (Fin.partialProd x) := by
  rw [evaluate,gen,linearCombination_single,one_smul]

omit [Group G] in
lemma linear_ext {q r : Chains R G n →ₗ[R] A}
    (h : ∀ x, q (gen R x) = r (gen R x)) : q = r := by
  ext z
  exact h z

lemma eval_cochain (q : Chains R G n →ₗ[R] A) : evaluate R (cochain q) = q := by
  apply linear_ext
  intro x; rw [eval_gen,cochain,edges_prod]

lemma cochain_eval (f : C G A (n+1)) (h : Inv f) :
    cochain (evaluate R f) = f := by
  ext v
  rw [cochain,eval_gen, ← congrFun (h (v 0)) (Fin.partialProd (edges v)),
    pull_apply,prod_edges]

lemma eval_δ (f : C G A (n+1)) (h : Inv f) : evaluate R (δ f) = (evaluate R f).comp d := by
  apply linear_ext
  intro x
  have he : Fin.partialProd x ∘ Fin.succ = L (x 0) ∘ Fin.partialProd (fun i => x i.succ) :=
    funext fun i => Fin.partialProd_succ' x i
  rw [eval_gen,δ_apply, Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_smul,
    Fin.succAbove_zero,he,←pull_apply (L (x 0)) f,h,LinearMap.comp_apply,d_gen,map_add,
    map_sum,eval_gen]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← Fin.partialProd_contractNth,map_smul,eval_gen, ← Int.cast_smul_eq_zsmul R]
  simp only [Int.cast_pow, Int.cast_neg, Int.cast_one, Fin.val_succ]

lemma cochain_d (q : Chains R G n →ₗ[R] A) : δ (cochain q) = cochain (q.comp d) := by
  have h : Inv (δ (cochain q)) := fun g =>
    by rw [← δ_pull,cochain_inv q g]
  have he := cochain_eval (R := R) _ h
  rw [eval_δ _ (cochain_inv q),eval_cochain] at he
  exact he.symm

lemma exact_dual (h : Acyclic G A (n+1)) (q : Chains R G (n+1) →ₗ[R] A)
    (hq : ∀ z : Chains R G (n+2), q (d z) = 0) :
    ∃ w : Chains R G n →ₗ[R] A, ∀ z, w (d z) = q z := by
  have he : δ (cochain q) = 0 := by
    rw [cochain_d];exact funext fun v => hq _
  obtain ⟨b,hb,db⟩ := h _ (cochain_inv q) he
  have ht := eval_δ (R := R) b hb
  rw [db,eval_cochain] at ht
  exact ⟨evaluate R b,fun z => DFunLike.congr_fun ht.symm z⟩

end HaefligerThurston.Homogeneous
