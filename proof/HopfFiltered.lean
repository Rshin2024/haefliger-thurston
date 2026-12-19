import HopfBand
import HopfPolynomial
import HopfSeries

/-!
# The group-model consequences of the finite product formula

Each positive band has a nilpotent group and generator dilations
whenever its multiplication in exponential coordinates has the specified
Lie-polynomial form. The proof successively removes leading coefficients.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Band
open WeightedCE WeightedCE.Grading
open scoped commutatorElement

variable {L H : Type} [LieRing L] [LieAlgebra ℚ L] [Group H]
  {G : Grading L} {a N r : ℤ} {ha : 0 ≤ a}
  (M : Model (G.Slice a N ha) H)
include M

lemma lower_central (k : ℕ) :
    Dilation.level H k ≤ M.subgroup (stable G N ha (((k:ℤ)+1)*a)) := by
  induction k with
  | zero =>
    intro x _
    obtain ⟨y,rfl⟩ := M.exp.surjective x
    rw [M.exp_mem,Nat.cast_zero,zero_add,one_mul]
    exact mem_layer y
  | succ k ih =>
    rw [Dilation.level,Subgroup.lowerCentralSeries_succ,Subgroup.commutator_le]
    intro x hx y _
    obtain ⟨u,hu,rfl⟩ := ih hx
    obtain ⟨v,rfl⟩ := M.exp.surjective y
    apply M.commutator_mem
    rw [Nat.cast_succ,add_mul,one_mul]
    exact bracket_mem hu (mem_layer v)

theorem nilpotent (ha' : 1 ≤ a) : Group.IsNilpotent H := by
  rw [Subgroup.nilpotent_iff_lowerCentralSeries]
  refine ⟨N.toNat, le_bot_iff.mp ?_⟩
  intro x hx
  obtain ⟨u,hu,rfl⟩ := lower_central M _ hx
  have hs := le_mul_of_one_le_right (by omega : 0 ≤ (N.toNat:ℤ)+1) ha'
  rw [Subgroup.mem_bot, layer_zero hu (by omega), M.exp_zero]

lemma generated (P : Subgroup H) (hP : ∀ j ≥ a, ∀ x : G.Slice a N ha,
    Slice.incl x ∈ G.G j → M.exp x ∈ P) (d : ℕ)
    {x : G.Slice a N ha} (har : a ≤ r) (hr : N ≤ r+d) (hx : x ∈ layer G N ha r) :
    M.exp x ∈ P := by
  induction d generalizing r x with
  | zero =>
    rw [layer_zero hx (by omega), M.exp_zero]
    exact P.one_mem
  | succ d ih =>
    rcases le_or_gt N r with h|h
    · rw [layer_zero hx h,M.exp_zero]
      exact P.one_mem
    obtain ⟨y,hy,hxy⟩ := split hx har h
    have ht := M.difference (stable G N ha (r+1)) hxy
    obtain ⟨z,hz,ez⟩ := ht
    have k := P.mul_mem (ih (r:=r+1) (x:=z) (by omega) (by omega) hz) (hP r har y hy)
    rwa [ez, inv_mul_cancel_right] at k

theorem homogeneous_generation (P : Subgroup H) (hP : ∀ j ≥ a, ∀ x : G.Slice a N ha,
    Slice.incl x ∈ G.G j → M.exp x ∈ P) : P = ⊤ := by
  apply top_unique
  intro u _
  obtain ⟨x,rfl⟩ := M.exp.surjective u
  exact generated M P hP N.toNat le_rfl (by omega) (mem_layer x)

/-- T ↦ nT has the required integral power on every homogeneous generator. -/
theorem admits (ha' : 1 ≤ a) : Dilation.Admits H := by
  intro n hn
  have hn' : (n:ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  let D := M.transport (dilation hn')
  refine ⟨D,homogeneous_generation M _ ?_⟩
  intro j hj x hx
  apply Subgroup.subset_closure
  refine ⟨n^j.toNat,?_,?_⟩
  · simpa only [pow_one] using pow_dvd_pow n (show 1 ≤ j.toNat by omega)
  · have e : (n:ℚ)^j = ((n^j.toNat:ℕ):ℚ) := by
      rw [Nat.cast_pow, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    change M.transport (dilation hn') (M.exp x) = _
    rw [M.transport_exp, dilation_pure hn' hx,e,M.exp_pow]

end HaefligerThurston.Hopf.Band
