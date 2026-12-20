import TransportCore.PathsLeft

/-! The tensor differential squares to zero on every column. We use
the matrix equation only on its individual rows. -/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp
variable {A M I : Type} [Ring A] [AddCommGroup M] {D : DGA A}
  {L : Shape D} {h : I → ℕ} {n k : ℕ}

lemma signs (n m : ℕ) (z : M) : sign M (n+m) z = sign M n (sign M m z) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,sign_succ,sign_succ,ih]

lemma each_mem {B : Type} [AddCommGroup B] {v : I →₀ M} (f : (I →₀ M) →+ B)
    {S : AddSubgroup B} (h : ∀ i ∈ v.support, f (single i (v i)) ∈ S) :
    f v ∈ S := by
  rw [← Finsupp.sum_single v,Finsupp.sum,map_sum]
  exact sum_mem h

lemma each_eq {B : Type} [AddCommGroup B] {v : I →₀ M} (f g : (I →₀ M) →+ B)
    (h : ∀ i ∈ v.support, f (single i (v i)) = g (single i (v i))) :
    f v = g v := by
  rw [← Finsupp.sum_single v,Finsupp.sum,map_sum,map_sum]
  exact Finset.sum_congr rfl h

namespace Left
variable (W : Left L M)

def atCoeff (z : M) : (I →₀ A) →+ (I →₀ M) := (AddMonoidHom.eval z).comp W.attach

lemma atCoeff_single (i : I) (a : A) (z : M) :
    W.atCoeff z (single i a) = single i (W.act a z) := W.attach_single i a z

lemma atCoeff_right (a : A) (v : I →₀ A) (z : M) :
    W.atCoeff (W.act a z) v = W.atCoeff z (Wall.act a v) := by
  ext i
  change W.attach v (W.act a z) i = W.attach (Wall.act a v) z i
  rw [W.attach_apply,W.attach_apply,act_coeff,W.assoc]

lemma act_sign (k : ℕ) (a : A) (z : M) :
    W.act (sign _ k a) z = sign _ k (W.act a z) :=
  sign_natural k ((AddMonoidHom.eval z).comp W.act) a

lemma run_attach_one (X : Matrix L h) (z : M) (i : I) {a : A}
    (ha : a ∈ L.grade k) :
    W.run X (W.atCoeff z (single i a)) =
      W.atCoeff z (X.d (single i a)) +
        sign _ (h i+k) (W.atCoeff (W.d z) (single i a)) := by
  rw [W.atCoeff_single,W.run_single,W.leibniz,L.parity ha,W.act_sign,
    Matrix.d,total_single,map_add (W.atCoeff z),W.atCoeff_single,W.atCoeff_single,W.act_sign]
  change _ + W.atCoeff (W.act a z) (X.row i) = _
  rw [W.atCoeff_right,map_add,single_add,signs]
  have hs (l : ℕ) (x : M) : single i (sign M l x) = sign _ l (single i x) :=
    sign_natural l (singleAddHom i) x
  rw [hs (h i) (sign M k _),hs k]
  abel

theorem run_attach (X : Matrix L h) (z : M) {v : I →₀ A} (hv : v ∈ graded L h n) :
    W.run X (W.attach v z) = W.attach (X.d v) z + sign _ n (W.attach v (W.d z)) := by
  refine each_eq (v:=v) ((W.run X).comp (W.atCoeff z))
    ((W.atCoeff z).comp X.d + (sign (I →₀ M) n).comp (W.atCoeff (W.d z))) ?_
  intro i hi
  obtain ⟨le,e⟩ := degree_entry hv i hi
  have he := W.run_attach_one X z i e
  rw [Nat.add_sub_of_le le] at he
  exact he

lemma run_sq_single (X : Matrix L h) (i : I) (z : M) :
    W.run X (W.run X (single i z)) = 0 := by
  have he : X.d (X.row i) = 0 := X.flat i
  rw [W.run_single,map_add,W.run_single,sign_natural,W.square,map_zero,map_zero,single_zero,
    zero_add,W.run_attach X _ (X.homogeneous i),he,map_zero,AddMonoidHom.zero_apply,zero_add,
    sign_natural]
  cases e : h i with
  | zero =>
    have hb : X.row i = 0 := low_zero (h:=h) (by rw [← e];exact X.small i)
    simp [hb]
  | succ n => rw [Nat.succ_sub_one,sign_succ,neg_add_cancel]

theorem run_sq (X : Matrix L h) (v : I →₀ M) : W.run X (W.run X v) = 0 := by
  apply each_eq ((W.run X).comp (W.run X)) 0
  intro i _
  exact W.run_sq_single X i _

end Left
end FiniteOrderTools.Paths
