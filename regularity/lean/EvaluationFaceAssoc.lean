import EvaluationAssoc
/-!
# Associativity of the normalized merge on every finite substitution band

All T powers are nonnegative. The normalized merge loses no precision
in arbitrary polynomials of the shifted jets, including at the cutoff.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots.Arity
open Polynomial Hopf
attribute [local instance] Slots.coeffRing
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s₀ s t : ℝ}
    {j r N M a b d : ℕ}

lemma ext_congr (s : ℝ) {V W : Substitution ι j r} (h : Close (X : (A ι r)[X]) M V W)
    (f : (A ι j)[X]) :
    Cong (X : (A ι r)[X]) M ((sub s V).ext.hom f) ((sub s W).ext.hom f) := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [RingHom.map_add,RingHom.map_add];exact hf.add hg
  | monomial k x =>
    rw [←C_mul_X_pow_eq_monomial,RingHom.map_mul,RingHom.map_mul,RingHom.map_pow,
      RingHom.map_pow,Poly.Sub.ext_X,Poly.Sub.ext_X,Poly.Sub.ext_C,Poly.Sub.ext_C]
    exact (eval_close (coefficients ι r) (Poly.flat (D ι r)) h x).mul (Cong.refl _ _ _)

lemma send_congr (hs : 0 ≤ s) (h : s < t) (hd : b ≤ a) (hu : M ≤ N)
    {V W : Substitution ι j r} (e : Close (X : (A ι r)[X]) M V W) :
    send hs h hd hu V = send hs h hd hu W := by
  apply LieHom.ext;intro x
  apply Poly.polynomial_injective (S ι r t)
  intro i
  exact (spec hs h hd hu V x i).trans
    ((ext_congr s e (packed ι j s a N x i)).trans (spec hs h hd hu W x i).symm)

def combine (hs : 0 < s₀) (d N : ℕ) (V W : ι → (A ι r)[X]) :=
  Evaluation.insert (Poly.poly (D ι r)) (X^d) (cut ι r hs) (terms N) V W

theorem associative (hs : 0 < s₀) (hd : 0 < d) (N : ℕ) (U V W : ι → (A ι r)[X]) :
    Close (X : (A ι r)[X]) N
      (combine hs d N (combine hs d N U V) W)
      (combine hs d N U (combine hs d N V W)) := by
  have h := insert_assoc ((Poly.flat (D ι r)).pow d)
    (isRegular_X_pow _).left (bch1 N) (cut ι r hs) U V W
  exact fun i => (h i).power.weaken (Nat.le_mul_of_pos_left _ hd)

set_option maxHeartbeats 500000 in
/-- Associativity on a source band of any arity, with one triple
for each source field. This includes merge of three consecutive fields. -/
theorem merge_three (hs₀ : 0 < s₀) (hs : 0 ≤ s) (h : s<t) (hd : b ≤ a)
    (hu : M ≤ N) (hp : 0 < d) (U V W : Fin j → ι → (A ι r)[X]) :
    send (ι:=ι) (r:=r) (j:=j) hs h hd hu (fun p : Fin j × ι =>
      combine (ι:=ι) (r:=r) hs₀ d N (combine (ι:=ι) (r:=r) hs₀ d N (U p.1) (V p.1)) (W p.1) p.2) =
    send (ι:=ι) (r:=r) (j:=j) hs h hd hu (fun p : Fin j × ι =>
      combine (ι:=ι) (r:=r) hs₀ d N (U p.1) (combine (ι:=ι) (r:=r) hs₀ d N (V p.1) (W p.1)) p.2) :=
  by
    apply send_congr
    intro p
    exact (associative (ι:=ι) (r:=r) hs₀ hp N (U p.1) (V p.1) (W p.1) p.2).weaken hu

end HaefligerThurston.Evaluation.Slots.Arity
