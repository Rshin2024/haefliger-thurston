import FiniteCritical.OverlapActors

/-!
# Local jet estimate for the displaced fragments

Pointwise application of (8) gives (18) at the precise argument T_i.
The coarse estimates used to prove the map is small have different
constants from the final inequality.
-/

noncomputable section
namespace Critical.Overlap
open Set Metric Equiv FiniteOrderTools.Rapid
open scoped ContDiff

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : Type*} {N r M : ℕ} {K θ A R : ℝ}
variable {g : Fin N → Perm X} {Q : Fin (N+1) → Perm X}
variable {E O : Set X} {P : Grid I O r M K} {p : I → Fin N → ℝ} {h : X → X}

def mass (P : Grid I O r M K) (p : I → Fin N → ℝ) (i : Fin N) (x : X) :=
  ∑ q ∈ P.active x, p q i

lemma Weights.mass_le (w : Weights P g p θ) (i : Fin N) (x : X) :
    mass P p i x ≤ M := by
  have hu := Finset.sum_le_card_nsmul (P.active x) (fun q => p q i) 1
    (fun q _ => (w.bounds i q).2)
  rw [nsmul_eq_mul, mul_one] at hu
  exact hu.trans (Nat.cast_le.mpr (P.count x))

def fragmentCost (r : ℕ) (K : ℝ) := chainFactor r * jetCost r K
def transportCost (r : ℕ) (K : ℝ) := Calculus.conjCost r 2 1 * fragmentCost r K
def overlapCost (r : ℕ) (K : ℝ) := chainFactor r * transportCost r K
def coarseCost (r M : ℕ) (K : ℝ) := (fragmentCost r K + transportCost r K) * M

lemma fragmentCost_nonneg (r : ℕ) (hk : 1 ≤ K) : 0 ≤ fragmentCost r K :=
  (mul_pos (chainFactor_pos _) (jetCost_pos _ (zero_lt_one.trans_le hk))).le

lemma transportCost_nonneg (r : ℕ) (hk : 1 ≤ K) : 0 ≤ transportCost r K :=
  mul_nonneg (Calculus.conjCost_nonneg _ (by norm_num) zero_le_one) (fragmentCost_nonneg r hk)

lemma overlapCost_nonneg (r : ℕ) (hk : 1 ≤ K) : 0 ≤ overlapCost r K :=
  mul_nonneg (chainFactor_pos _).le (transportCost_nonneg r hk)

lemma coarseCost_nonneg (r M : ℕ) (hk : 1 ≤ K) : 0 ≤ coarseCost r M K :=
  mul_nonneg (add_nonneg (fragmentCost_nonneg r hk) (transportCost_nonneg r hk))
    (Nat.cast_nonneg _)

lemma Weights.local_to_coarse (w : Weights P g p θ) (ha : 0 ≤ A)
    (i : Fin N) (x : X) {D : ℝ} (hd : 0 ≤ D) (hb : D ≤ fragmentCost r K + transportCost r K) :
    D * A * mass P p i x ≤ coarseCost r M K * A := by
  apply (mul_le_mul_of_nonneg_left (w.mass_le i x) (mul_nonneg hd ha)).trans
  rw [coarseCost,mul_right_comm D]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)) ha

namespace Rows

lemma fragment_reg (z : Rows P p h Q) (i : Fin N) :
    ContDiff ℝ r (fragment Q i : X → X) :=
  (z.regular i.succ).comp (z.back i.castSucc)

lemma fragment_back (z : Rows P p h Q) (i : Fin N) :
    ContDiff ℝ r ((fragment Q i).symm : X → X) :=
  (z.regular i.castSucc).comp (z.back i.succ)

lemma fragment_at (z : Rows P p h Q) (w : Weights P g p θ)
    (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A) (i : Fin N) (y : X) :
    At ((fragment Q i : X → X)-id) r y
      (fragmentCost r K * A * mass P p i ((Q i.castSucc).symm y)) := by
  rw [z.fragment_eq]
  have k := comp_unit (P.field_regular he ho hh (w.bounds i)) (z.back i.castSucc)
    (P.field_at he ho hh (w.bounds i) ((Q i.castSucc).symm y)) (z.unit i.castSucc y)
  exact k.mono le_rfl (le_of_eq (by unfold fragmentCost mass; ring))

lemma transport_reg (z : Rows P p h Q) (a : Actors g r R) (i : Fin N) :
    ContDiff ℝ r (transport g Q i : X → X) :=
  (a.regular i).comp ((z.fragment_reg i).comp (a.back i))

lemma transport_back (z : Rows P p h Q) (a : Actors g r R) (i : Fin N) :
    ContDiff ℝ r ((transport g Q i).symm : X → X) :=
  (a.regular i).comp ((z.fragment_back i).comp (a.back i))

theorem transport_at (z : Rows P p h Q) (w : Weights P g p θ)
    (a : Actors g r R) (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A)
    (hs : coarseCost r M K * A ≤ 1) (i : Fin N) (y : X) :
    At ((transport g Q i : X → X)-id) r y
      (transportCost r K * A * mass P p i ((Q i.castSucc).symm ((g i).symm y))) := by
  have hu := z.fragment_at w he ho hh i ((g i).symm y)
  have hb := (w.local_to_coarse hh.nonneg i ((Q i.castSucc).symm ((g i).symm y))
    (fragmentCost_nonneg r P.constant)
    (le_add_of_nonneg_right (transportCost_nonneg r P.constant))).trans hs
  have ht := Calculus.conjugation (g := (g i : X → X)) (v := ((g i).symm : X → X))
    (u := (fragment Q i : X → X) - id)
    ((a.fixed i).regular.of_le (by simp)) (a.back i) ((z.fragment_reg i).sub contDiff_id)
    (g i).apply_symm_apply (a.derivative i) (a.reverse i y) hu hb
  rw [add_sub_cancel] at ht
  exact ht.mono le_rfl (le_of_eq (by unfold transportCost; ring))

/-- The sharp estimate (18) uses unit control of the preceding product. -/
theorem increment_at (z : Rows P p h Q) (w : Weights P g p θ)
    (a : Actors g r R) (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A)
    (hs : coarseCost r M K * A ≤ 1) (i : Fin N) (x : X)
    (hp : Small r 1 1 (path g Q i.castSucc)) :
    At ((path g Q i.succ : X → X) - (path g Q i.castSucc : X → X)) r x
      (overlapCost r K * A * mass P p i (argument g Q i x)) := by
  have eq : (path g Q i.succ : X → X) - (path g Q i.castSucc : X → X) =
      ((transport g Q i : X → X) - id) ∘ (path g Q i.castSucc : X → X) := by
    rw [path_succ]; rfl
  rw [eq]
  have ht := z.transport_at w a he ho hh hs i (path g Q i.castSucc x)
  have hc := comp_unit ((z.transport_reg a i).sub contDiff_id) hp.regular ht (hp.size x)
  exact hc.mono le_rfl (le_of_eq (by unfold overlapCost argument; ring))

lemma fixes (z : Rows P p h Q) (hh : Flat E h r A)
    (j : Fin (N+1)) (x : X) (hx : x ∉ E) : Q j x = x := by
  have hz : h x = 0 := by
    apply norm_eq_zero.mp
    rw [← norm_iteratedFDeriv_zero (𝕜:=ℝ),hh.outside x hx 0 (Nat.zero_le _),norm_zero]
  have he := congrFun (z.disp j) x
  rw [Pi.sub_apply, id_eq, P.field_value,hz,smul_zero] at he
  exact sub_eq_zero.mp he

lemma fragment_small (z : Rows P p h Q) (w : Weights P g p θ)
    (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A)
    (hu : E ⊆ closedBall (0:X) (5/8)) (i : Fin N) :
    Small r 1 (coarseCost r M K * A) (fragment Q i) := by
  have hB : E ⊆ closedBall (0:X) 1 := hu.trans (closedBall_subset_closedBall (by norm_num))
  refine ⟨fun x hx => fragment_fixed (z.fixes hh) i (fun e => hx (hB e)),
    z.fragment_reg i, z.fragment_back i, fun y => ?_⟩
  exact (z.fragment_at w he ho hh i y).mono le_rfl (w.local_to_coarse hh.nonneg
    i _ (fragmentCost_nonneg r P.constant) (le_add_of_nonneg_right (transportCost_nonneg r P.constant)))

lemma transport_small (z : Rows P p h Q) (w : Weights P g p θ)
    (a : Actors g r R) (he : E ⊆ O) (ho : Oᶜ.Nonempty) (hh : Flat E h r A)
    (hu : E ⊆ closedBall (0:X) (5/8)) (hs : coarseCost r M K * A ≤ 1) (i : Fin N) :
    Small r 1 (coarseCost r M K * A) (transport g Q i) := by
  refine ⟨?_,z.transport_reg a i,z.transport_back a i, fun y => ?_⟩
  · intro x hx
    have he' : (g i).symm x ∉ E := fun e =>
      hx (a.image_unit hu i ⟨_,e,Equiv.apply_symm_apply ..⟩)
    exact (congrArg (g i) (fragment_fixed (z.fixes hh) i he')).trans (Equiv.apply_symm_apply ..)
  exact (z.transport_at w a he ho hh hs i y).mono le_rfl (w.local_to_coarse hh.nonneg
    i _ (transportCost_nonneg r P.constant) (le_add_of_nonneg_left (fragmentCost_nonneg r P.constant)))

end Rows
end Critical.Overlap
