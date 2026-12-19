import PlaceResident

/-!
# Simplicial placement maps

These are actual morphisms of Mathlib simplicial sets, so they induce
the corresponding maps on integral chains and simplicial homology.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid AffinePlot CategoryTheory Simplicial
open ThinArray (Weight Witness Simplex)

variable {I S D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {B : Plan I S} {a : Weight I} {b : Weight S} {v : Witness b} {n m : ℕ} {K : ℝ}

def fitted (B : Plan I S) (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (K : ℝ) : SSet.{0} where
  obj s := Resident B a D P K s.unop.len
  map f := ↾fun σ => σ.pull (fun i => corner (f.unop.toOrderHom i))
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro σ
    exact Resident.pull_id σ
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro σ
    change σ.pull _ = (σ.pull _).pull _
    rw [Resident.pull_comp]
    simp only [bary_corner]
    rfl

def includeFitted : fitted B a D P K ⟶ ThinArray.simultaneous a ℝ (D × P) where
  app _ := ↾fun σ => σ.family
  naturality _ _ _ := rfl

def placeOrdinary (hB : B.Suitable a) (hK : 1 ≤ K) (o : S) :
    fitted B a D P K ⟶ simplicial (Space D P) where
  app _ := ↾fun σ => σ.output hB hK o
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro σ
    exact Resident.output_pull σ hB hK _ o

def placeSimultaneous (hB : B.Suitable a) (hK : 1 ≤ K) (e : v.val = B.L) :
    fitted B a D P K ⟶ ThinArray.simultaneous b (ℝ × D) P where
  app _ := ↾fun σ => σ.placed hB hK e
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro σ
    exact Resident.placed_pull σ hB hK e _

namespace Resident

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
def mask (U : Set I) (σ : Resident B a D P K n) : Resident B a D P K n where
  family := ThinArray.Simplex.mask U σ.family
  fit i t := by
    by_cases hi : i ∈ U
    · rw [ThinArray.Simplex.mask_mem hi]; exact σ.fit _ _
    · rw [ThinArray.Simplex.mask_out hi,ThinArray.constant_value]
      exact fun _ _ => rfl

lemma mask_pull (U : Set I) (σ : Resident B a D P K n) (u : Fin (m+1) → Point n) :
    (mask U σ).pull u = mask U (σ.pull u) := by
  apply Resident.ext
  intro i
  exact congrArg (fun τ : Simplex a ℝ (D × P) m => τ.val i)
    (ThinArray.Simplex.mask_pull U σ.family u)

lemma mask_sample (U : Set I) (σ : Resident B a D P K n) (hB : B.Suitable a) (t : Point n) :
    (mask U σ).sample hB t = B.select (σ.sample hB t) U := by
  apply Subtype.ext
  funext i
  change ((ThinArray.Simplex.mask U σ.family).val i).val t =
    ThinArray.cut U (σ.sample hB t).val i
  by_cases hi : i ∈ U
  · rw [ThinArray.Simplex.mask_mem hi,ThinArray.cut_mem _ hi]
    rfl
  · rw [ThinArray.Simplex.mask_out hi,ThinArray.constant_value,ThinArray.cut_out _ hi]

end Resident

def selectFitted (U : Set I) : fitted B a D P K ⟶ fitted B a D P K where
  app _ := ↾fun σ => Resident.mask U σ
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro σ
    exact (Resident.mask_pull U σ _).symm

end HaefligerThurston.Placement
