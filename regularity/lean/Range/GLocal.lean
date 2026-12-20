import Range.GFlag
import Range.GParam
import Range.RRead
import Range.BAtom

/-! # A common system of small parameter cells and open spatial carriers -/
noncomputable section
namespace HTRange.Geo
open FiniteTransport HTRange.R

variable {p n r B : ℕ}

/-- One open region per atom. A child region coming from a parent atom
is contained in that atom's region, including for a change of first flag object. -/
structure Local (D : ArrowData p n r B) {W : Shape p B → Set (Set (E n))}
    (A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())) (ρ : ℝ) where
  V : ∀ {k}, SmallCell p B ρ k → Set (E n)
  P : ∀ {k} (c : SmallCell p B ρ k), Partition (V c) (A.ι c.first)
  openV : ∀ {k} (c : SmallCell p B ρ k), IsOpen (V c)
  balls : ∀ {k} (c : SmallCell p B ρ k) i, BallUnion r ((P c).part i)
  F : ∀ {k} (c : SmallCell p B ρ k), ChartOn r (Δ k) (D.K c.first)
  into : ∀ {k} (c : SmallCell p B ρ k) i t,
    Set.MapsTo ((F c).f t) ((A.P c.first).part i) ((P c).part i)
  nested : ∀ {k m} (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1)) i,
    (P (c.sub e)).region ((A.refines (c.arrow e)).imageMask {i}) ⊆ (P c).part i
  face : ∀ {k m} (c : SmallCell p B ρ k) (e : Fin (m+1) ↪o Fin (k+1)) (t : Δ m) x,
    x ∈ D.K c.first → (F c).f (stdSimplex.map e t) x =
      (F (c.sub e)).f t ((D.chart (c.arrow e)).f () x)
  constant : ∀ {k} (c : SmallCell p B ρ k), D.Inclusions c.val.γ →
    ∀ t x, x ∈ D.K c.first → (F c).f t x = x
  vertex : ∀ (c : SmallCell p B ρ 0), c.val.h = 0 →
    ∀ t x, x ∈ D.K c.first → (F c).f t x = x

end HTRange.Geo
