import HopfMorph
import HopfSymbol

/-!
# Exact powers on the associated graded of the central extension

The n-dilation acts on the factor of total weight m by the nᵐ-th
power. This separates distinct weights integrally.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Positive
open WeightedCE WeightedCE.Grading Band Local Local.Integral
open scoped commutatorElement IsMulCommutative

variable {L H : Type} [LieRing L] [LieAlgebra ℚ L] [Group H]
  {D : Grading L} {a N : ℤ} {ha : 0 ≤ a} {ts : Terms}
  (P : Positive ts D N ha H)
  {i j k m : ℕ} {x y z : D.Slice a N ha} {u v w : Extension H}

variable {n : ℕ}

lemma log_pow (u : Extension H) (n : ℕ) : P.log (u^n) = (n:ℚ) • P.log u := by
  apply P.stage.exp.injective
  rw [P.exp_log,show P.stage.exp ((n:ℚ) • P.log u) = (P.stage.exp (P.log u))^n from
    P.stage.model.exp_pow _ _,P.exp_log]
  exact map_pow (universal H).extension.p u n

lemma scale_pure (hn : 0 < n) (hx : hom i x) :
    Band.dilation (positive_rat hn) x = ((n^i:ℕ):ℚ) • x := by
  rw [dilation_pure _ hx,Nat.cast_pow,zpow_natCast]

lemma leading_scale (hn : 0 < n) (hu : ord i (P.log u)) :
    ord (i+1) (P.log (P.δ hn u) - P.log (u^(n^i))) := by
  have h : ord (i+1) (Band.dilation (positive_rat hn) (P.log u - component i (P.log u))) :=
    (graded D (n:ℚ)).lower hu.rest
  rw [map_sub,scale_pure hn (hom_component _ i)] at h
  have e := h.sub (hu.rest.smul ((n^i:ℕ):ℚ))
  rw [smul_sub,sub_sub_sub_cancel_right] at e
  rw [P.log_scale,P.log_pow]
  exact e

lemma scale_generator (hn : 0 < n) (hu : u ∈ P.generators m) :
    P.π m (P.δ hn u) = (P.π m u)^(n^m) := by
  obtain ⟨i,j,hi,hj,h,u,v,hu,hv,rfl⟩ := hu
  rw [map_commutatorElement,map_commutatorElement,map_commutatorElement]
  rcases h.eq_or_lt with rfl|h
  · rw [P.same_left hj le_rfl (P.leading_scale hn hu) (P.scale_preserves hn hv),
      P.same_right hi le_rfl (by rw [P.log_pow]; exact hu.smul _) (P.leading_scale hn hv),
      map_pow,map_pow,Dilation.both_powers (P.comm_center hi hj le_rfl hu hv),pow_add]
  · rw [P.comm_deeper hi hj h (P.scale_preserves hn hu) (P.scale_preserves hn hv),
      P.comm_deeper hi hj h hu hv,one_pow]

lemma scale_power (hn : 0 < n) (hu : u ∈ P.F m) :
    P.π m (P.δ hn u) = (P.π m u)^(n^m) := by
  unfold F at hu
  induction hu using Subgroup.closure_induction with
  | mem u hu => exact P.scale_generator hn hu
  | one => simp
  | mul x y hx hy ex ey =>
    have c : Commute (P.π m x) (P.π m y) := Subgroup.mem_center_iff.mp (P.π_center hy) _
    rw [map_mul,map_mul,ex,ey,map_mul,c.mul_pow]
  | inv x _ h => rw [map_inv,map_inv,h,map_inv,inv_pow]

lemma torsion_free (hm : 1 ≤ m) (hu : u ∈ P.F m) (hn : 0 < n)
    (e : (P.π m u)^n = 1) : u ∈ P.F (m+1) := by
  rw [← P.scale_F hn, ← P.π_one, P.scale_power hn hu]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 by omega)
  rw [pow_succ',pow_mul,e,one_pow]

lemma next_of_power (h : k < m) (hu : u ∈ P.F m)
    (he : P.δ (show 0 < (2:ℕ) by decide) u = u^(2^k)) : u ∈ P.F (m+1) := by
  have e := P.scale_power (show 0 < (2:ℕ) by decide) hu
  rw [he,map_pow] at e
  have hp : (2:ℕ)^k < 2^m := pow_lt_pow_right₀ (by decide) h
  apply P.torsion_free (by omega) hu (Nat.sub_pos_of_lt hp)
  apply mul_left_cancel (a:=(P.π m u)^(2^k))
  rw [← pow_add,Nat.add_sub_of_le hp.le,e,mul_one]

lemma separated (hu : u ∈ P.F (m+1))
    (he : P.δ (show 0 < (2:ℕ) by decide) u = u^(2^m)) : u = 1 := by
  have h (j : ℕ) : u ∈ P.F (m+1+j) := by
    induction j with
    | zero => exact hu
    | succ j ih => exact P.next_of_power (m:=m+1+j) (k:=m) (by omega) ih he
  have e := h (2*N).toNat
  rwa [P.last (by omega),Subgroup.mem_bot] at e

end HaefligerThurston.Hopf.Positive
