import SlotGeometry

/-! Assemble the raw arrays from the pointwise geometry. -/
noncomputable section
open Filter
namespace HaefligerThurston.Slots
open HaefligerThurston.Summation HaefligerThurston.Local
variable {G X : Type} [Group G] [MulAction G X] [FaithfulSMul G X] {D : Scale G}
namespace Box
variable (B : Box D X)

lemma col_spec (x : Grid G) (hx : x ∈ B.small) :
    B.preserved.act B.T (B.raw x) = B.raw (colUp x) := by
  rw [raw_value _ _ (B.includeSmall hx),raw_value _ _ (B.includeSmall (B.col hx))]
  apply Subtype.ext
  let a : B.L := ⟨x,B.includeSmall hx⟩
  let b : B.L := ⟨colUp x,B.includeSmall (B.col hx)⟩
  change tail (fun ν => B.T * B.seq a ν * B.T⁻¹) = tail (B.seq b)
  exact tail_eq.mpr (Eventually.of_forall fun ν => (B.chart a ν).col (B.chart b ν))

lemma up_spec (x : Grid G) (hx : x ∈ B.small) :
    B.preserved.act B.R (B.raw x) = B.raw (rowUp x) := by
  rw [raw_value _ _ (B.includeSmall hx),raw_value _ _ (B.includeSmall (B.up hx))]
  apply Subtype.ext
  let a : B.L := ⟨x,B.includeSmall hx⟩
  let b : B.L := ⟨rowUp x,B.includeSmall (B.up hx)⟩
  change tail (fun ν => B.R * B.seq a ν * B.R⁻¹) = tail (B.seq b)
  exact tail_eq.mpr (Eventually.of_forall fun ν => (B.chart a ν).up (B.chart b ν))

def packing : Packing (Central.identity D.K) G where
  D := B.small
  P := B.raw
  mul {x y} hx hy := by
    rw [B.raw_value x (B.includeSmall hx),B.raw_value y (B.includeSmall hy),
        B.raw_value _ (B.includeSmall (B.small.mul_mem hx hy)),←map_mul]; rfl
  cut := B.minor
  get := B.extraction
  col := B.col
  up := B.up
  down := B.down
  factors := fun hx hy h => B.localData.factors hx hy h
  T := B.preserved.act B.T
  R := B.preserved.act B.R
  Tfix := by intro x hx; change x = 1 at hx; rw [hx,map_one]
  Rfix := by intro x hx; change x = 1 at hx; rw [hx,map_one]
  square e := by
    change B.preserved.act B.R (B.preserved.act B.T e) = B.preserved.act B.T (B.preserved.act B.R e)
    rw [← Preserved.act_mul, ← Preserved.act_mul, B.commute.eq]
  col_spec {x} hx {e} he := by
    change e = B.raw x at he
    subst e
    exact B.col_spec x hx
  up_spec {x} hx {e} he := by
    change e = B.raw x at he
    subst e
    exact B.up_spec x hx

end Box
end HaefligerThurston.Slots
