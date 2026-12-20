import HopfChain
import HopfWeights

/-!
# Direct integral degree-two vanishing for positive graded bands

On each central weight quotient the leading cocycle factors through CE
homology. The dilation T ↦ 2T separates the weights, so an increase in
weight on the central relations gives vanishing of their whole image.
-/

noncomputable section
namespace HaefligerThurston.Hopf.Positive
open WeightedCE WeightedCE.Grading Band Local Local.Integral
open scoped commutatorElement IsMulCommutative

variable {L M G H : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [Group G] [Group H] {D : Grading L} {T : Grading M}
  {a b N U : ℤ} {ha : 0 ≤ a} {hb : 0 ≤ b} {ts : Terms}
  {P : Positive ts D N ha G} {R : Positive ts T U hb H}
  {i j k m : ℕ} {x y z : D.Slice a N ha} {u v w : Extension G}


namespace Morphism
variable (f : Morphism P R)

lemma kill_weight (kill : Kills f.lie 2) (d : ℕ) (hm : 1 ≤ m)
    (hN : 2*N ≤ (m:ℤ)+d) (hu : u ∈ P.F m) (he : u.x = 1) : f.push u = 1 := by
  induction d generalizing m u with
  | zero =>
    rw [P.last (by omega),Subgroup.mem_bot] at hu
    rw [hu,map_one]
  | succ d ih =>
    let h₂ : 0 < (2:ℕ) := by decide
    let w := P.δ h₂ u / u^(2^m)
    have hw : w ∈ P.F (m+1) := by
      unfold w; rw [← P.π_one,map_div,P.scale_power h₂ hu,map_pow,div_eq_mul_inv,mul_inv_cancel]
    have e : w.x = 1 := by
      let p := (universal G).extension.p
      have a : p (P.δ h₂ u) = P.scale h₂ u.x := rfl
      change p w = 1
      unfold w; rw [map_div, a, he, map_one, map_pow, show p u = 1 from he, one_pow, div_one]
    have h := ih (by omega) (by omega) hw e
    unfold w at h; rw [map_div,f.scale_natural h₂,map_pow,div_eq_one] at h
    exact R.separated (f.raise_weight kill hm hu he) h

theorem kill_relation (kill : Kills f.lie 2)
    (hu : u ∈ commutator (Extension G)) (he : u.x = 1) : f.push u = 1 :=
  f.kill_weight kill (2*N).toNat (by decide) (by omega) (P.start hu) he

/-- A positive, grading-preserving map of Lie algebras with zero map
on H₂ induces the zero map on the actual integral homology of the
corresponding discrete groups. No comparison or rationalization input. -/
theorem integral_two (kill : Kills f.lie 2) : induced f.groupMap 2 = 0 := by
  rw [induced_two_zero_iff]
  intro w
  rw [← encode_ker, MonoidHom.mem_ker,encode_map]
  apply f.kill_relation kill (preserves_commutator (encode G) w.property.2)
  rw [encode_x]
  exact w.property.1

end Morphism

/-- Direct comparison for the two projections used in the construction. -/
theorem integral_projection (P : Positive ts D N ha G) (R : Positive ts T U hb H)
    (W : GradedMap D T) (hba : b ≤ a) (hUN : U ≤ N) :
    (Kills (W.projection (ha:=ha) (hb:=hb) hba hUN) 1 →
      induced (P.stage.map R.stage (W.projection hba hUN)) 1 = 0) ∧
    (Kills (W.projection (ha:=ha) (hb:=hb) hba hUN) 2 →
      induced (P.stage.map R.stage (W.projection hba hUN)) 2 = 0) := by
  have : LieRing.IsNilpotent (T.Slice b U hb) := Slice.nilpotent T R.pos
  exact ⟨Direct.integral_one P.norm P.stage R.stage,
    (projection P R W hba hUN).integral_two⟩

end HaefligerThurston.Hopf.Positive
