import FirstOrder.APlace
import FirstOrder.LAction
import TransportCore.AssemblyRoute

/-! Slot positions, finite paths, and affine motions on occupied balls. -/
noncomputable section
namespace HTFirst.S
open FiniteTransport Filter Metric

def radius (δ q : ℝ) := Real.exp (-(δ*q))

structure Site (n : ℕ) (I D : Type) where
  c : I × D → E n
  l : I × D → ℝ

variable {n : ℕ} {I D : Type} {Q : I × D → ℝ}

structure Safe (Q : I × D → ℝ) (u : Site n I D) : Prop where
  pos : ∀ s, 0 < u.l s
  sep : ∀ i, Pairwise fun a b => Disjoint
    (closedBall (u.c (i,a)) (u.l (i,a) * Q (i,a)))
    (closedBall (u.c (i,b)) (u.l (i,b) * Q (i,b)))
  bdd : ∀ s, ‖u.c s‖ + u.l s * Q s ≤ 2
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in cofinite, u.l s * Q s ≤ ε

structure Track (n : ℕ) (I D : Type) (Q : I × D → ℝ) where
  len : I × D → ℕ
  c : I × D → ℕ → E n
  l : I × D → ℕ → ℝ
  pos : ∀ s j, 0 < l s j
  sep : ∀ i a b j k, j ≤ len (i,a) → k ≤ len (i,b) → (a,j) ≠ (b,k) →
    Disjoint (closedBall (c (i,a) j) (l (i,a) j * Q (i,a)))
      (closedBall (c (i,b) k) (l (i,b) k * Q (i,b)))
  bdd : ∀ s j, j ≤ len s → ‖c s j‖ + l s j * Q s ≤ 2
  small : ∀ ε : ℝ, 0 < ε → ∀ᶠ s in cofinite, ∀ j, j ≤ len s → l s j * Q s ≤ ε

def Track.first (t : Track n I D Q) : Site n I D := ⟨fun s => t.c s 0, fun s => t.l s 0⟩
def Track.last (t : Track n I D Q) : Site n I D :=
  ⟨fun s => t.c s (t.len s), fun s => t.l s (t.len s)⟩

def Moves (t : Track n I D Q) {K : Type}
    (color : (I × D) × ℕ → K) (act : K → Local.Actor n I) : Prop :=
  ∀ s j, j < t.len s → ∀ y : E n, ‖y‖ ≤ Q s →
    (act (color (s,j))).toPerm s.1 (t.c s j + t.l s j • y) =
      t.c s (j+1) + t.l s (j+1) • y

inductive Link (Q : I × D → ℝ) : Site n I D → Site n I D → Prop where
  | refl (u) : Link Q u u
  | symm {u v} : Link Q u v → Link Q v u
  | trans {u v w} : Link Q u v → Link Q v w → Link Q u w
  | track (t : Track n I D Q) {K : Type} [Fintype K] (color : (I × D) × ℕ → K)
      (act : K → Local.Actor n I) (hm : Moves t color act) : Link Q t.first t.last
  | direct {u v : Site n I D} (hu : Safe Q u) (hv : Safe Q v) (B : Local.Actor n I)
      (hm : ∀ s, ∀ y : E n, ‖y‖ ≤ Q s →
        B.toPerm s.1 (u.c s + u.l s • y) = v.c s + v.l s • y) : Link Q u v

def located (e : E n) (δ : I → ℝ) (q : D → ℝ) (μ : I × D → ℝ) : Site n I D where
  c s := radius (δ s.1) (q s.2) • e
  l s := radius (δ s.1) (q s.2) * μ s

end HTFirst.S

