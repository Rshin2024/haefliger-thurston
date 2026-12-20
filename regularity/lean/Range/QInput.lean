import Range.Address
import Range.MTypes

/-! # The simultaneous placement interface -/
noncomputable section
namespace HTRange
open FiniteTransport Metric Critical.Shift

variable {n r p B k : ℕ} {M : Marks}

structure SizeX (ε : ℝ) (u : XObj n r Set.univ k) : Prop where
  support : ∀ s, Supported (closedBall (0 : E n) 1) (u.val.val s)
  jet : ∀ s (j : ℕ), j ≤ r → ∀ x : E n,
    ‖iteratedFDeriv ℝ j ((u.val.val s : E n → E n) - id) x‖ ≤ ε

structure SizeY (ε : ℝ) (u : YObj n r M Set.univ k) : Prop where
  base : SizeX ε u.base
  entry : ∀ i l, SizeX ε (u.entry i l)

namespace Grid

variable (g : Grid p n (r-1) B) (D : Set (Addr p))

structure PlacesX (f : D → XObj n r Set.univ k) (u : XObj n r (g.K D) k) : Prop where
  chart : ∀ (a : D) s (x : E n), ‖x‖ ≤ 1 →
    u.val.val s (g.chart a.val x) = g.chart a.val ((f a).val.val s x)
  off : ∀ s (x : E n), (∀ a : D, x ∉ g.slot a.val) → u.val.val s x = x

structure Places (f : D → YObj n r M Set.univ k) (u : YObj n r M (g.K D) k) : Prop where
  base : g.PlacesX D (fun a => (f a).base) u.base
  entry : ∀ i l, g.PlacesX D (fun a => (f a).entry i l) (u.entry i l)

end Grid

def Simultaneous (n r p B : ℕ) : Prop :=
  ∀ (g : Grid p n (r-1) B) (D : Set (Addr p)), (∀ a ∈ D, Legal B a) →
    IsCompact (g.K D) → (Pairwise fun a b : D => Disjoint (g.slot a.val) (g.slot b.val)) →
    ∀ {k : ℕ} {M : Marks} (f : D → YObj n r M Set.univ k) (C : ℝ),
      (∀ a, SizeY (C / (B:ℝ)^a.val.1) (f a)) →
        ∃ u : YObj n r M (g.K D) k, g.Places D f u

end HTRange
