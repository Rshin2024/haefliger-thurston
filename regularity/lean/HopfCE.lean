import HopfBar
import JetConclusion

/-!
# The precise comparison input

On the Lie side we take the homogeneous Chevalley–Eilenberg cycles
modulo boundaries. On the discrete side we take mathlib's rational
group homology. A comparison square below only asks for two maps,
naturality and injectivity at the target. No vanishing is assumed.
-/

noncomputable section
namespace HaefligerThurston.Hopf
open CategoryTheory

namespace CE
open WeightedCE
variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {k : ℕ}

def cycles (L : Type) [LieRing L] [LieAlgebra ℚ L] (k : ℕ) : Submodule ℚ (E L) :=
  W (⊤ : Submodule ℚ L) k ⊓ LinearMap.ker d

def boundaries (L : Type) [LieRing L] [LieAlgebra ℚ L] (k : ℕ) : Submodule ℚ (cycles L k) :=
  ((W (⊤ : Submodule ℚ L) (k+1)).map d).comap (cycles L k).subtype

lemma boundary_cycle (z : E L) (h : z ∈ W ⊤ (k+1)) : d z ∈ cycles L k :=
  ⟨d_mem stable_top h, d_sq z⟩

abbrev H (L : Type) [LieRing L] [LieAlgebra ℚ L] (k : ℕ) :=
  (cycles L k) ⧸ boundaries L k

lemma chain (f : L →ₗ⁅ℚ⁆ M) {z : E L} (h : z ∈ W ⊤ k) :
    d (ExteriorAlgebra.map f.toLinearMap z) = ExteriorAlgebra.map f.toLinearMap (d z) := by
  have hl : LieOn f.toLinearMap ⊤ := by
    intro x _ y _
    change ⁅f x, f y⁆ - f ⁅x,y⁆ = 0
    exact sub_eq_zero.mpr f.map_lie'.symm
  exact hl.chain h

def mapCycles (f : L →ₗ⁅ℚ⁆ M) (k : ℕ) : cycles L k →ₗ[ℚ] cycles M k :=
  ((ExteriorAlgebra.map f.toLinearMap).toLinearMap.comp (cycles L k).subtype).codRestrict _
    (by
      intro z
      refine ⟨WeightedCE.map_mem f.toLinearMap (fun _ _ => Submodule.mem_top) z.property.1,?_⟩
      change d (ExteriorAlgebra.map f.toLinearMap z.val) = 0
      rw [chain f z.property.1, show d z.val = 0 from z.property.2, map_zero])

lemma map_boundaries (f : L →ₗ⁅ℚ⁆ M) (k : ℕ) :
    boundaries L k ≤ (boundaries M k).comap (mapCycles f k) := by
  intro z hz
  obtain ⟨y,hy,he⟩ := Submodule.mem_map.mp hz
  change d y = z.val at he
  refine Submodule.mem_map.mpr ⟨_,WeightedCE.map_mem f.toLinearMap
    (fun _ _ => Submodule.mem_top) hy,?_⟩
  exact (chain f hy).trans (congrArg _ he)

def induced (f : L →ₗ⁅ℚ⁆ M) (k : ℕ) : H L k →ₗ[ℚ] H M k :=
  (boundaries L k).mapQ (boundaries M k) (mapCycles f k) (map_boundaries f k)

lemma zero_iff (f : L →ₗ⁅ℚ⁆ M) (k : ℕ) : induced f k = 0 ↔ Kills f k := by
  constructor
  · intro h z hz he
    let v : cycles L k := ⟨z,hz,he⟩
    have q : Submodule.Quotient.mk (mapCycles f k v) = (0 : H M k) := by
      change induced f k (Submodule.Quotient.mk v) = 0
      rw [h, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero (boundaries M k)).mp q
  · intro h
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := (boundaries L k).mkQ_surjective x
    exact (Submodule.Quotient.mk_eq_zero (boundaries M k)).mpr
      (h v.val v.property.1 v.property.2)

end CE

abbrev rationalRep (G : Type) [Group G] := Rep.trivial ℚ G ℚ
abbrev RatHomology (G : Type) [Group G] (n : ℕ) := groupHomology (rationalRep G) n

variable {G H : Type} [Group G] [Group H]

def ratId (p : G →* H) : rationalRep G ⟶ Rep.res p (rationalRep H) := 𝟙 _

abbrev rationalMap (p : G →* H) (n : ℕ) : RatHomology G n →ₗ[ℚ] RatHomology H n :=
  (groupHomology.map (B := rationalRep H) p (ratId p) n).hom

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {f : L →ₗ⁅ℚ⁆ M} {p : G →* H} {k : ℕ}

/-- Data supplied by a natural rational Suslin–Wodzicki comparison.
Only injectivity in the target degree is needed. -/
structure Comparison (f : L →ₗ⁅ℚ⁆ M) (p : G →* H) (k : ℕ) where
  source : RatHomology G k →ₗ[ℚ] CE.H L k
  target : RatHomology H k →ₗ[ℚ] CE.H M k
  faithful : Function.Injective target
  natural : ∀ x, target (rationalMap p k x) = CE.induced f k (source x)

theorem Comparison.zero (C : Comparison f p k) (h : WeightedCE.Kills f k) :
    rationalMap p k = 0 := by
  apply LinearMap.ext
  intro x
  apply C.faithful
  rw [C.natural, (CE.zero_iff f k).mpr h, LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

theorem Comparison.zero_iff (C : Comparison f p k) (onto : Function.Surjective C.source) :
    rationalMap p k = 0 ↔ WeightedCE.Kills f k := by
  refine ⟨?_,C.zero⟩
  intro h
  rw [← CE.zero_iff]
  apply LinearMap.ext
  intro x
  obtain ⟨a,rfl⟩ := onto x
  rw [← C.natural, h, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]

end HaefligerThurston.Hopf
