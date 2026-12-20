import Range.CSupport
import Range.QInput
import Range.MAffine

/-! # Bounding a restricted marked input by its parameter diameter -/
namespace HTRange
open FiniteTransport Critical.Component

variable {n r m k : ℕ} {M : Marks} {C C' : ℝ}

theorem C.UnitX.reparam {x : XObj n r Set.univ k} (hx : HTRange.C.UnitX x)
    (u : Δ m → Δ k) (hu : Continuous u) : HTRange.C.UnitX (x.reparam u hu) :=
  fun s => (hx (u s)).mul (hx (u (origin m))).inv

theorem C.UnitY.reparam {x : YObj n r M Set.univ k} (hx : HTRange.C.UnitY x)
    (u : Δ m → Δ k) (hu : Continuous u) : HTRange.C.UnitY (x.reparam u hu) :=
  ⟨hx.1.reparam u hu, fun i l => (hx.2 i l).reparam u hu⟩

theorem GoodX.mono {x : XObj n r Set.univ k} (hx : GoodX C x) (h : C ≤ C') :
    GoodX C' x :=
  ⟨hx.support, fun a b j hj y =>
    (hx.jet a b j hj y).trans (mul_le_mul_of_nonneg_right h dist_nonneg)⟩

theorem Good.mono {x : YObj n r M Set.univ k} (hx : Good C x) (h : C ≤ C') :
    Good C' x :=
  ⟨hx.base.mono h, fun i l => (hx.entry i l).mono h⟩

theorem GoodX.reparam {x : XObj n r Set.univ k} (hx : GoodX C x) (hC : 0 ≤ C)
    (u : Δ m → Δ k) (hu : Continuous u) {δ : ℝ}
    (hd : ∀ s, dist (u s) (u (origin m)) ≤ δ) : SizeX (C * δ) (x.reparam u hu) := by
  refine ⟨HTRange.C.UnitX.reparam hx.support u hu, ?_⟩
  intro s j hj y
  exact (hx.jet (u (origin m)) (u s) j hj y).trans (mul_le_mul_of_nonneg_left (hd s) hC)

theorem Good.reparam {x : YObj n r M Set.univ k} (hx : Good C x) (hC : 0 ≤ C)
    (u : Δ m → Δ k) (hu : Continuous u) {δ : ℝ}
    (hd : ∀ s, dist (u s) (u (origin m)) ≤ δ) : SizeY (C * δ) (x.reparam u hu) :=
  ⟨hx.base.reparam hC u hu hd, fun i l => (hx.entry i l).reparam hC u hu hd⟩

end HTRange
