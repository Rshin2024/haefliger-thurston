import TransportCore.PathsPosLift

/-!
# Uniform polynomial costs in bounded neighboring windows

The initial array need not have monotone width. To bound an output
at stage k, it suffices to supply a common upper bound B for the
inputs in a fixed window around k. Neither the window nor the
exponent depends on the array or on k.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Pos
open Refinement Refinement.Tuples
open scoped Classical

def Poly (f : (ℕ → ℕ) → ℕ → ℕ) :=
  ∃ R e : ℕ, ∀ M k B, (∀ i, Near R k i → M i ≤ B) → f M k ≤ (B+2)^e

namespace Poly
variable {f g : (ℕ → ℕ) → ℕ → ℕ}

lemma start : Poly id :=
  ⟨0,1,fun _ k B h => by rw [pow_one];exact (h k (Near.self _ _)).trans (Nat.le_add_right B _)⟩

lemma constant (C : ℕ) : Poly (fun _ _ => C) :=
  ⟨0,C,fun M k B _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)⟩

lemma smaller (h : Poly g) (a : ∀ M i, f M i ≤ g M i) : Poly f := by
  obtain ⟨R,e,b⟩ := h
  exact ⟨R,e,fun M k B c => (a _ _).trans (b M k B c)⟩

lemma add (a : Poly f) (b : Poly g) : Poly (fun M k => f M k + g M k) := by
  obtain ⟨c,e,h⟩ := a
  obtain ⟨d,l,t⟩ := b
  refine ⟨max c d,max e l+1,fun M k B w => ?_⟩
  have x := (h M k B (fun i m => w i (m.widen (le_max_left c d)))).trans
    (Nat.pow_le_pow_right (by omega) (le_max_left e l))
  have y := (t M k B (fun i m => w i (m.widen (le_max_right c d)))).trans
    (Nat.pow_le_pow_right (by omega) (le_max_right e l))
  apply (Nat.add_le_add x y).trans
  rw [← two_mul,pow_succ']
  exact Nat.mul_le_mul_right _ (by omega)

lemma mul (a : Poly f) (b : Poly g) : Poly (fun M k => f M k * g M k) := by
  obtain ⟨c,e,h⟩ := a
  obtain ⟨d,l,t⟩ := b
  refine ⟨max c d,e+l,fun M k B w => ?_⟩
  rw [pow_add]
  exact Nat.mul_le_mul (h M k B fun i m => w i (m.widen (le_max_left c d)))
    (t M k B fun i m => w i (m.widen (le_max_right c d)))

lemma pow (a : Poly f) (n : ℕ) : Poly (fun M k => f M k ^ n) := by
  obtain ⟨R,e,h⟩ := a
  exact ⟨R,e*n,fun M k B w => by rw [pow_mul];exact Nat.pow_le_pow_left (h M k B w) _⟩

lemma neighbors (a : Poly f) (r : ℕ) : Poly (fun M => Stage.neighbors r (f M)) := by
  obtain ⟨R,e,h⟩ := a
  refine ⟨r+R,2*r+1+e,fun M k B u => ?_⟩
  have x : ∀ i ∈ window r k, f M i ≤ (B+2)^e :=
    fun i l => h M i B fun j hj => u j ((in_window.mp l).join hj)
  apply (Finset.sum_le_sum x).trans
  rw [Finset.sum_const,smul_eq_mul,pow_add]
  exact Nat.mul_le_mul_right _ ((window_size r k).trans
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)))

lemma cap (a : Poly f) (q F R D : ℕ) : Poly (fun M k => Pos.cap q F R D (f M k)) := by
  obtain ⟨e,h⟩ := Cube.polynomial q (F*D)
  have y : Poly (fun M k => (size R (f M k) + F*f M k+2)^e) :=
    ((((constant _).mul (a.add (constant _))).add ((constant _).mul a)).add (constant _)).pow _
  refine (y.add (y.add (a.add (constant 1)))).smaller ?_
  intro M k
  exact Nat.add_le_add (h _ _).1 (Nat.add_le_add (h _ _).2 le_rfl)

end Poly

namespace Stage
variable {A B : Type} [AddCommGroup A] [AddCommGroup B] (S : Stage A)

lemma raise_poly {f : (ℕ → ℕ) → ℕ → ℕ} (a : Poly f) :
    Poly (fun M => S.raiseLimit (f M)) :=
  (Poly.constant _).mul (a.neighbors _)

lemma budgets_poly (r q R D : ℕ) {f : (ℕ → ℕ) → ℕ → ℕ} (a : Poly f) :
    Poly (fun M => S.budgets r q R D (f M)) := by
  induction r generalizing q R D f with
  | zero => exact a.cap _ _ _ _
  | succ r ih =>
    exact (a.cap _ _ _ _).add (ih _ _ _ (S.raise_poly (a.cap _ _ _ _)))

theorem cost_poly (r D : ℕ) : Poly (S.cost r D) :=
  Poly.start.add (S.budgets_poly _ _ _ _
    ((Poly.constant _).add (S.raise_poly Poly.start)))

lemma budgets_agree (T : Stage B) (c : S.reach=T.reach) (f : S.fee=T.fee)
    (r q R D : ℕ) (M : ℕ → ℕ) : S.budgets r q R D M = T.budgets r q R D M := by
  have hb : S.bound = T.bound := by funext q R D M k;rw [bound,bound,f]
  have hr : S.raiseLimit = T.raiseLimit := by funext M k;rw [raiseLimit,raiseLimit,c,f]
  induction r generalizing q R D M with
  | zero => simp [budgets,hb]
  | succ r ih => simp [budgets,ih,hb,raiseD,visit,hr,c,f]

lemma cost_agree (T : Stage B) (c : S.reach=T.reach) (f : S.fee=T.fee)
    (r D : ℕ) (M : ℕ → ℕ) : S.cost r D M = T.cost r D M := by
  have hr : S.raiseLimit = T.raiseLimit := by funext M k;rw [raiseLimit,raiseLimit,c,f]
  simp [cost,S.budgets_agree T c f,startD,startLimit,hr,raiseD,c,f]

end Stage
end FiniteOrderTools.Paths.Pos
