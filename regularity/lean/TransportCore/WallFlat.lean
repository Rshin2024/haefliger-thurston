import TransportCore.WallFiltration

/-! The obstruction to square zero is detected solely on the basis.
The partial form allows inductive extension by one height. -/
noncomputable section
namespace FiniteOrderTools.Wall
open Finsupp
variable {A : Type} [Ring A] {I : Type}

open FiniteOrderTools.Refinement
variable {R : Type} [Ring R] {D : DGA A} {C : DGA R}
    {L : Shape D} {M : Shape C} {h : I → ℕ} {n r : ℕ} {z : I →₀ A}
    {g : I → I →₀ A}


def Flat (D : DGA A) (h : I → ℕ) (g : I → I →₀ A) (r : ℕ) :=
  ∀ i, h i < r → total D h g (g i) = 0

lemma single_obstruction (dg : Decreases h g) (wg : Weights L h g)
    (i : I) (a : A) :
    total D h g (total D h g (single i a)) = act a (total D h g (g i)) := by
  rw [total_single,map_add,total_single,sign_natural,D.square,map_zero,map_zero,single_zero,
    zero_add,total_right (wg i)]
  suffices e : act (sign A (h i) (D.d a)) (g i) =
      -(act (sign A (h i-1) (D.d a)) (g i)) by rw [e];abel
  cases t : h i with
  | zero =>
    have u := dg i
    rw [t] at u
    simp only [low_zero u,map_zero,neg_zero]
  | succ j =>
    rw [Nat.succ_sub_one,sign_succ]
    ext
    rw [neg_apply,act_coeff,act_coeff,mul_neg]

lemma total_sq (dg : Decreases h g) (wg : Weights L h g) (p : Flat D h g r)
    (a : z ∈ low A h r) : total D h g (total D h g z) = 0 := by
  apply column_eq ((total D h g).comp (total D h g)) 0
  intro i hi
  rw [AddMonoidHom.comp_apply,single_obstruction dg wg,p _ (low_iff.mp a _ hi),map_zero,
    AddMonoidHom.zero_apply]

lemma total_same {g' : I → I →₀ A} (D : DGA A)
    (e : ∀ i, h i < r → g i = g' i) (a : z ∈ low A h r) :
    total D h g z = total D h g' z := by
  apply column_eq
  intro i hi
  rw [total_single,total_single,e _ (low_iff.mp a _ hi)]

namespace Map
variable (φ : Map L M)

def send (φ : Map L M) : (I →₀ A) →+ (I →₀ R) :=
  diag fun _ => φ.f.toAddMonoidHom

lemma send_coeff (z : I →₀ A) (i : I) : φ.send z i = φ.f (z i) := diag_coeff _ _ _

lemma send_single (i : I) (x : A) : φ.send (single i x) = single i (φ.f x) :=
  diag_single _ _ _

lemma send_act (x : A) (v : I →₀ A) : φ.send (act x v) = act (φ.f x) (φ.send v) := by
  ext
  rw [send_coeff,act_coeff,act_coeff,send_coeff,map_mul]

lemma send_low (a : z ∈ low A h r) : φ.send z ∈ low R h r := diag_low _ a

lemma send_graded (a : z ∈ graded L h n) : φ.send z ∈ graded M h n :=
  diag_graded (fun _ _ _ e => φ.deg e) a

lemma send_total {g' : I → I →₀ R}
    (e : ∀ i, h i < r → φ.send (g i) = g' i)
    (a : z ∈ low A h r) :
    φ.send (total D h g z) = total C h g' (φ.send z) := by
  apply column_eq (φ.send.comp (total D h g)) ((total C h g').comp φ.send)
  intro i hi
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,total_single,map_add,
    send_single,send_act,e _ (low_iff.mp a i hi),send_single,total_single,φ.chain]
  exact congrArg (fun x => single i x + act (φ.f (z i)) (g' i))
    (sign_natural _ φ.f.toAddMonoidHom _)

end Map
end FiniteOrderTools.Wall
