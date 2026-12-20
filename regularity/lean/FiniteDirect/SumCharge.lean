import FiniteDirect.Sum

/-!
# Lift-independent charge and a finite comparison formula

The final factor of `stair_compare` is retained, even when the two products
of column commutators agree only after projecting to the base group.
-/

open scoped commutatorElement
namespace FiniteOrderTools.Summation
noncomputable section
variable {G E : Type} [Group G] [Group E]

lemma commute_with_comm {a b c : E} (h : Commute a b) (k : Commute a c) :
    Commute a ⁅b,c⁆ := by
  rw [commutatorElement_def]
  exact ((h.mul_right k).mul_right h.inv_right).mul_right k.inv_right

lemma comm_pair_mul {a b c d : E} (hab : Commute a b) (had : Commute a d)
    (hcb : Commute c b) (hcd : Commute c d) :
    ⁅a*b,c*d⁆ = ⁅a,c⁆ * ⁅b,d⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, commutatorElement_mul_left_eq_conj_mul,
    commutatorElement_mul_left_eq_conj_mul, hcb.symm.commutator_eq, had.commutator_eq,
    mul_one, mul_inv_cancel, one_mul, mul_one, (commute_with_comm hab had).eq,
    mul_inv_cancel_right, mul_assoc _ c, (commute_with_comm hcb hcd).eq,
    ← mul_assoc, mul_inv_cancel_right]

namespace Central

variable (C : Central E G)

lemma bracket_mul {a b c d : G} (hab : Commute (C.lift a) (C.lift b))
    (had : Commute (C.lift a) (C.lift d)) (hcb : Commute (C.lift c) (C.lift b))
    (hcd : Commute (C.lift c) (C.lift d)) :
    C.bracket (a*b) (c*d) = C.bracket a c * C.bracket b d := by
  rw [C.bracket_eq (show C.p (C.lift a * C.lift b) = _ by rw [map_mul,C.p_lift,C.p_lift])
      (show C.p (C.lift c * C.lift d) = _ by rw [map_mul,C.p_lift,C.p_lift])]
  exact comm_pair_mul hab had hcb hcd

/-- The variable c may itself be a product of lifted commutators. -/
def charge (T : MulAut E) (u : G) (c : E) := (C.lift u)⁻¹ * T (C.lift u) * c

variable {T R : MulAut E}

lemma charge_eq (hT : C.Fixes T) {u : G} {x : E} (hx : C.p x = u) (c : E) :
    C.charge T u c = x⁻¹ * T x * c := by
  let z := (C.lift u)⁻¹ * x
  have hz : C.p z = 1 := C.diff ((C.p_lift u).trans hx.symm)
  have ex : x = C.lift u * z := by simp [z]
  unfold charge
  rw [ex, map_mul, hT z hz, mul_inv_rev, mul_assoc z⁻¹, ← mul_assoc _ (T _) z,
    (C.central hz _).symm.eq, inv_mul_cancel_left]

lemma charge_spec (hT : C.Fixes T) {u : G} {x : E} (hx : C.p x = u) (c : E) :
    T x * c = x * C.charge T u c := by
  rw [C.charge_eq hT hx, mul_assoc x⁻¹, mul_inv_cancel_left]

lemma charge_kernel {u : G} {c : E} (h : C.p (T (C.lift u)) * C.p c = u) :
    C.p (C.charge T u c) = 1 := by
  rw [charge, map_mul, map_mul, map_inv, C.p_lift, mul_assoc, h, inv_mul_cancel]

lemma charge_move (hT : C.Fixes T) {u u' : G} {c c' e z : E}
    (hk : C.p (C.charge T u c) = 1)
    (hu : u' = u * C.p e) (he : T e * c' = c * e * z) :
    C.charge T u' c' = C.charge T u c * z := by
  have hx : C.p (C.lift u * e) = u' := by rw [map_mul, C.p_lift, hu]
  apply mul_left_cancel (a := C.lift u * e)
  rw [← C.charge_spec hT hx, map_mul, mul_assoc, he, ← mul_assoc, ← mul_assoc,
    C.charge_spec hT (C.p_lift u), mul_assoc _ _ e, (C.central hk e).eq]
  simp only [mul_assoc]

lemma charge_mul (hT : C.Fixes T) {u v : G} {c d : E}
    (hk : C.p (C.charge T u c) = 1)
    (h : Commute c (T (C.lift v))) :
    C.charge T (u*v) (c*d) = C.charge T u c * C.charge T v d := by
  apply C.charge_move hT hk (by rw [C.p_lift])
  rw [← mul_assoc, ← h.eq, mul_assoc, C.charge_spec hT (C.p_lift v), ← mul_assoc]

lemma charge_shift (hT : C.Fixes T) (hR : C.Fixes R)
    (hRT : ∀ x, R (T x) = T (R x)) {u v : G} {c d : E}
    (hk : C.p (C.charge T u c) = 1) (hu : C.p (R (C.lift u)) = v)
    (hc : R c = d) :
    C.charge T v d = C.charge T u c := by
  rw [← hR _ hk, C.charge_eq hT hu, charge, map_mul, map_mul, map_inv, hRT, hc]

@[simp] lemma charge_one (hT : C.Fixes T) : C.charge T 1 1 = 1 := by
  rw [C.charge_eq hT (map_one C.p)]
  simp

lemma fixes_pow (hT : C.Fixes T) (k : ℕ) : C.Fixes (T^k) := by
  intro z hz
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ']
    change T ((T^k) z) = z
    rw [ih, hT z hz]

end Central

/-- Relative change of the first n partial factors before column transport. -/
def delta (c c' : ℕ → E) (n : ℕ) := (run c n)⁻¹ * run c' n

@[simp] lemma delta_zero (c c' : ℕ → E) : delta c c' 0 = 1 := by simp [delta]

lemma delta_succ (c c' : ℕ → E) (n : ℕ) :
    delta c c' (n+1) = (c n)⁻¹ * delta c c' n * c' n := by
  rw [delta, delta, run_succ, run_succ, mul_inv_rev]
  simp only [mul_assoc]

lemma delta_step (c c' : ℕ → E) (n : ℕ) :
    delta c c' n * c' n = c n * delta c c' (n+1) := by
  rw [delta_succ, mul_assoc (c n)⁻¹, mul_inv_cancel_left]

/-- Shift the nth factor by exactly n columns. -/
def stair (T : MulAut E) (c : ℕ → E) := run (fun i => (T^i) (c i))

def changeStair (T : MulAut E) (c c' : ℕ → E) :=
  stair T (fun i => delta c c' (i+1))

lemma stair_succ (T : MulAut E) (c : ℕ → E) (n : ℕ) :
    stair T c (n+1) = stair T c n * (T^n) (c n) := rfl

lemma change_succ (T : MulAut E) (c c' : ℕ → E) (n : ℕ) :
    changeStair T c c' (n+1) =
    changeStair T c c' n * (T^n) (delta c c' (n+1)) := rfl

/-- Cancellation in all the changed columns, retaining the endpoint.
Both commutations will follow from disjoint slot support. -/
theorem stair_compare (T : MulAut E) (c c' : ℕ → E) (d : ℕ)
    (hnext : ∀ n < d, Commute ((T^(n+1)) (delta c c' (n+1))) (stair T c' (n+1)))
    (hprev : ∀ n < d, Commute (changeStair T c c' n) ((T^n) (c n))) :
    T (changeStair T c c' d) * stair T c' d =
      stair T c d * changeStair T c c' d * (T^d) (delta c c' d) := by
  induction d with
  | zero => simp [changeStair,stair]
  | succ n ih =>
    have hn := hnext n (Nat.lt_succ_self n)
    have hp := hprev n (Nat.lt_succ_self n)
    have ih' := ih (fun i hi => hnext i (Nat.lt_succ_of_lt hi))
      (fun i hi => hprev i (Nat.lt_succ_of_lt hi))
    have step := congrArg (T^n) (delta_step c c' n)
    rw [map_mul, map_mul] at step
    have ht (x : E) : T ((T^n) x) = (T^(n+1)) x := by rw [pow_succ']; rfl
    rw [change_succ, map_mul, ht, mul_assoc, hn.eq, ← mul_assoc, stair_succ T c',
        ← mul_assoc, ih', mul_assoc _ ((T^n) (delta c c' n)) ((T^n) (c' n)), step,
        ← mul_assoc _ ((T^n) (c n)) _, mul_assoc _ (changeStair T c c' n) _,
        hp.eq, stair_succ T c]
    simp only [mul_assoc]

end
end FiniteOrderTools.Summation
