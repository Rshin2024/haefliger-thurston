import Uniform.Rank
import FirstOrder.Classification

/-! # Finite orders inside the uniform derivative path space -/
noncomputable section
namespace RegularityProfile
open Cardinal
open scoped Topology TensorProduct

theorem finite_result (d : ℕ) :
    ConnectedInRange (↑(d+1 : ℕ)) (finite d).pos ↔ d+1 = 1 := by
  refine Iff.trans ?_ (FiniteOrders.classification (d+1) (Nat.succ_pos d))
  constructor
  · intro h n hn
    exact carry_through (atFiniteFiber d n).symm (h n hn)
  · intro h n hn
    exact carry_through (atFiniteFiber d n) (h n hn)

theorem finite_extensions (d : ℕ) :
    SphereProperty (↑(d+1 : ℕ)) (finite d).pos ↔ d+1 = 1 := by
  refine Iff.trans ?_ (FiniteOrders.classification_spheres (d+1) (Nat.succ_pos d))
  constructor
  · intro h n hn
    exact carry_fill (atFiniteFiber d n).symm (h n hn)
  · intro h n hn
    exact carry_fill (atFiniteFiber d n) (h n hn)

theorem at_one (n : ℕ) (hn : 0 < n) (x : Fiber 1 le_rfl n) (i : ℕ) :
    Subsingleton (π_ i (Fiber 1 le_rfl n) x) :=
  (PlainHaefliger.onHomotopy (atFiniteFiber 0 n) x i).subsingleton_congr.mpr
    (FiniteOrders.first_order n hn _ i)

theorem rank_at_finite (d : ℕ) (hd : 0 < d) (x : @Framed (finite d) (2*d)) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ (2*d+2) (@Framed (finite d) (2*d)) x))
      = 2 ^ ℵ₀ :=
  (rationalize (2*d) x).trans ((transfer_rank (2*d) (atFiniteFiber d (2*d)) x).trans
    (FiniteOrders.integral_rank d hd _))

theorem first_failure (d : ℕ) (hd : 0 < d) (x : @Framed (finite d) (2*d)) :
    (∀ i : ℕ, i < 2*d+2 → Subsingleton (π_ i (@Framed (finite d) (2*d)) x)) ∧
    Nontrivial (π_ (2*d+2) (@Framed (finite d) (2*d)) x) ∧
    #(π_ (2*d+2) (@Framed (finite d) (2*d)) x) = 2 ^ ℵ₀ := by
  let _ : NeZero d := ⟨Nat.ne_of_gt hd⟩
  let e := atFiniteFiber d (2*d)
  let a := PlainHaefliger.onHomotopy e x
  refine ⟨fun i hi => (a i).subsingleton_congr.mpr (HTFamily.through_succ d (e x) i (by omega)),
      ?_, (Cardinal.mk_congr (a (2*d+2))).trans (HTFamily.first_cardinal d (e x))⟩
  rw [← not_subsingleton_iff_nontrivial,(a (2*d+2)).subsingleton_congr]
  exact not_subsingleton_iff_nontrivial.mpr (HTFamily.first_failure d (e x))

theorem finite_family (d : ℕ) (hd : 0 < d) :
    ∃ f : (ℕ → Bool) → C(Sphere (2*d+2),@Framed (finite d) (2*d)),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧ ∀ a, ¬ Bounds (f a) := by
  obtain ⟨F,hF,he⟩ := FiniteOrders.many_spheres d hd
  exact transfer_family (atFiniteFiber d (2*d)) F hF he

#print axioms rank_at_finite
#print axioms first_failure
#print axioms finite_family
end RegularityProfile
