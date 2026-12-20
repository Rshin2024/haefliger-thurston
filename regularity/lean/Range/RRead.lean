import Range.RNative
import Range.RAggBase
import Range.PDescent

/-! Corrected evaluations are needed only on nonempty native cells within
the finite degree range and the common diameter bound. -/
noncomputable section
namespace HTRange.R
open FiniteOrderTools.AffinePlot

abbrev SmallCell (p B : ℕ) (ρ : ℝ) (k : ℕ) :=
  {c : Cell p B k // c.h ≤ p ∧ k ≤ p ∧ Narrow ρ c.v}

variable {p B h k m : ℕ} {ρ : ℝ}

namespace SmallCell

abbrev first (c : SmallCell p B ρ k) := c.val.first

def sub (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1)) :
    SmallCell p B ρ m :=
  ⟨c.val.sub e, (c.val.sub_h_le e).trans c.property.1,
    (show m ≤ k by simpa using Fintype.card_le_of_injective _ e.injective).trans c.property.2.1,
    fun i j => c.property.2.2 (e i) (e j)⟩

def arrow (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1)) :
    Arrow c.first (c.sub e).first := c.val.arrow e

def face (c : SmallCell p B ρ (k+1)) (i : Fin (k+2)) : SmallCell p B ρ k :=
  c.sub i.succAboveOrderEmb

def faceArrow (c : SmallCell p B ρ (k+1)) (i : Fin (k+2)) :
    Arrow c.first (c.face i).first := c.arrow i.succAboveOrderEmb

@[simp] theorem sub_val (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1)) :
    (c.sub e).val = c.val.sub e := rfl

@[simp] theorem face_val (c : SmallCell p B ρ (k+1)) (i : Fin (k+2)) :
    (c.face i).val = c.val.face i := rfl

theorem face_v (c : SmallCell p B ρ (k+1)) (i : Fin (k+2)) :
    (c.face i).val.v = c.val.v ∘ i.succAbove := rfl

end SmallCell

/-- Select exactly the flag dimensions seen by this word. -/
abbrev smallNative (α : Flag p B h) (v : Fin (k+1) → Point (p+1))
    (hh : h ≤ p) (hk : k ≤ p) (hv : Supported α v) (ht : Narrow ρ v) :
    SmallCell p B ρ k :=
  ⟨native α v hv, (native_h_le α v hv).trans hh, hk, ht⟩

/-- The target of each operator is already the global chain model. -/
structure NativeEval (S : System p B) (ρ : ℝ) where
  eval : ∀ {k} (c : SmallCell p B ρ k), (S.D c.first).A →+ S.Y.A
  grade : ∀ {k m} (c : SmallCell p B ρ k) {x : (S.D c.first).A},
    x ∈ (S.D c.first).grade m → eval c x ∈ S.Y.grade (m+k)
  zero_d : ∀ {m} (c : SmallCell p B ρ 0) {x : (S.D c.first).A},
    x ∈ (S.D c.first).grade m →
      S.Y.d (eval c x) = eval c ((S.D c.first).d x)
  succ_d : ∀ {k m} (c : SmallCell p B ρ (k+1)) {x : (S.D c.first).A},
    x ∈ (S.D c.first).grade m →
      S.Y.d (eval c x) =
        (∑ i : Fin (k+2), (-1:ℤ)^i.val • eval (c.face i) ((S.push (c.faceArrow i)).linear x)) +
        (-1:ℤ)^(k+1) • eval c ((S.D c.first).d x)
  mixed : ∀ {k m} (c : SmallCell p B ρ k) {x : (S.D c.first).A},
    m+k ≤ p → x ∈ (S.D c.first).grade m → x ∈ S.mixed c.first → eval c x = 0
  mixed_push : ∀ {s t : Shape p B} (e : Arrow s t) {m} {x : (S.D s).A},
    x ∈ (S.D s).grade m → x ∈ S.mixed s → (S.push e).linear x ∈ S.mixed t

end HTRange.R
