import EvaluationArityMatch
import Mathlib.RingTheory.Ideal.Quotient.Operations
/-!
# Associativity of the normalized cutoff law without any cancellation of χ

The relation is tested modulo one more power before canceling the scale.
To handle the cutoff, lift it to X+Cχ with X spatially constant, cancel
this monic polynomial modulo the chosen power, and specialize X at zero.
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Hopf Polynomial
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [CommRing A] [Algebra ℚ A]
  {D : Chart ι A} {z : A} {n : ℕ} {ts : Terms}

theorem merge_assoc (hz : Flat D z) (hr : IsLeftRegular z) (hb : BCH (n+1) ts)
    (P Q U : ι → A) :
    Close z n (merge D z ts (merge D z ts P Q) U) (merge D z ts P (merge D z ts Q U)) := by
  have e := scaled_faithful (n:=n+1) hz hr (merge D z ts (merge D z ts P Q) U)
    (merge D z ts P (merge D z ts Q U)) (by simp only [← reverse_bch hb hz, mul_assoc])
  exact fun i => Cong.cancel hr (e i)

lemma branch_twist (D : Chart ι A) (z c : A) (P Q : ι → A) (t : Term) :
    c • branch D z c P Q t = tree D z (c • P) (c • Q) t := by
  induction t with
  | first | second => rfl
  | bracket a b ha hb => rw [branch,tree,smul_comm c z,twist_intertwines,ha,hb]

lemma insert_twist (D : Chart ι A) (z c : A) (ts : Terms) (P Q : ι → A) :
    c • insert D z c ts P Q = merge D z ts (c • P) (c • Q) := by
  simp only [insert,merge,smul_add]
  congr 1
  induction ts with
  | nil => simp [correction,extra]
  | cons t ts ih =>
    obtain ⟨q,a,b⟩ := t
    rw [correction,extra,smul_add,ih,smul_comm c q,branch_twist]

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ A] in
lemma constant_regular (h : IsLeftRegular z) : IsLeftRegular (C z) := by
  intro p q he
  apply Polynomial.ext; intro k
  have e := congrArg (fun v : A[X] => v.coeff k) he
  change (C z * p).coeff k = (C z * q).coeff k at e
  rw [coeff_C_mul,coeff_C_mul] at e
  exact h e

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ A] in
lemma mapped_iff {p q : A[X]} :
    Cong (C z) n p q ↔
      p.map (Ideal.Quotient.mk (Ideal.span {z^n})) =
      q.map (Ideal.Quotient.mk (Ideal.span {z^n})) := by
  rw [Cong,← C_pow,C_dvd_iff_dvd_coeff]
  constructor
  · intro h
    apply Polynomial.ext; intro k
    rw [coeff_map,coeff_map,Ideal.Quotient.eq,Ideal.mem_span_singleton,←coeff_sub]
    exact h k
  · intro h k
    have e := congrArg (fun v => Polynomial.coeff v k) h
    rw [coeff_map,coeff_map,Ideal.Quotient.eq,Ideal.mem_span_singleton,←coeff_sub] at e
    exact e

omit [Fintype ι] [DecidableEq ι] [Algebra ℚ A] in
lemma monic_cancel {p q : A[X]} {c : A}
    (h : Cong (C z) n ((X+C c)*p) ((X+C c)*q)) : Cong (C z) n p q := by
  rw [mapped_iff,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_add,map_X,map_C] at h
  rw [mapped_iff]
  exact (monic_X_add_C _).isRegular.left h

theorem insert_assoc (hz : Flat D z) (hr : IsLeftRegular z) (hb : BCH (n+1) ts)
    (c : A) (P Q U : ι → A) :
    Close z n (insert D z c ts (insert D z c ts P Q) U)
      (insert D z c ts P (insert D z c ts Q U)) := by
  let D' := Poly.poly D
  let c' := X+C c
  let m := insert D' (C z) c' ts
  have hz' : Flat D' (C z) := by
    intro i
    change Poly.derive (D.d i) (C z) = _
    rw [Poly.derive_C,hz,map_zero]
  have e (p q u : ι → A[X]) : Close (C z) n (m (m p q) u) (m p (m q u)) := by
    have h : Close (C z) n (c' • m (m p q) u) (c' • m p (m q u)) := by
      unfold m
      simp only [insert_twist]
      exact merge_assoc hz' (constant_regular hr) hb _ _ _
    exact fun i => monic_cancel (c:=c) (h i)
  let φ := Poly.extend (identity D) (show Flat D 0 from fun _ => map_zero _)
  have hφ (x : A) : φ.hom (C x) = x := Poly.extend_C _ _ _
  have hχ : φ.hom c' = c := by rw [show c' = X+C c from rfl,RingHom.map_add,
    Poly.extend_X,hφ,zero_add]
  have hV (V : ι → A) : φ.hom ∘ (C ∘ V) = V := funext fun i => hφ (V i)
  have h : Close (φ.hom (C z)) n (φ.hom ∘ m (m (C ∘ P) (C ∘ Q)) (C ∘ U))
      (φ.hom ∘ m (C ∘ P) (m (C ∘ Q) (C ∘ U))) :=
    fun i => (e (C ∘ P) (C ∘ Q) (C ∘ U) i).map φ.hom
  unfold m D' at h
  simp only [φ.insert_map,hφ,hχ,hV] at h
  exact h
end HaefligerThurston.Evaluation
