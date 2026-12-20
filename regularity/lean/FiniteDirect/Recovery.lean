import FiniteDirect.BoxObject
import FiniteDirect.FrameThick
import FiniteDirect.FrameTrackFaces
import FiniteDirect.GermFill

/-!
# Interfaces for filling a compatible boundary of transverse germs

The spatial center is the origin. The compact closed cube enters in
the last step by a uniform small positive spatial rescaling.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter
open scoped Topology ContDiff

abbrev Disk (k : ℕ) := Hur.S (k+1)
abbrev View (n k : ℕ) := Parameters (k+1) × Model n → Model n
def center (n : ℕ) : Region n := ⟨{0},∅⟩
abbrev Cell (n k : ℕ) := Box.Germ (center n) k

variable {n m k : ℕ}

def facePoint (i : Fin (k+2)) (a : Δ k) : Edge k := cover k (i,a)

/-- Agreement on intersections in germs of the transverse motion
from a moving parameter into the fixed common center. -/
def Matches (u : Fin (k+2) → Cell n k) : Prop :=
  ∀ (i j : Fin (k+2)) (a b : Δ k), facePoint i a = facePoint j b →
    ∀ᶠ p : Δ k × Δ k × Model n in 𝓝 (a,b,0),
      facePoint i p.1 = facePoint j p.2.1 →
        rep (u i) p.1 a p.2.2 = rep (u j) p.2.1 b p.2.2

/-- The spatial chart is a first integral on each incident facet. -/
def Reads (u : Fin (k+2) → Cell n k) (φ : View n k) (x : Edge k) : Prop :=
  ∀ (i : Fin (k+2)) (a : Δ k), facePoint i a = x →
    ∀ᶠ p : Δ k × Δ k × Model n in 𝓝 (a,a,0),
      φ ((facePoint i p.2.1).val.val, rep (u i) p.1 p.2.1 p.2.2) =
      φ ((facePoint i p.1).val.val,p.2.2)

def Fill (n k : ℕ) : Prop :=
  ∀ u : Fin (k+2) → Cell n k, Matches u →
    ∃ v : Cell n (k+1), ∀ i, Box.pull i.succAbove v = u i

structure LocalRead (u : Fin (k+2) → Cell n k) (x : Edge k) where
  φ : View n k
  smooth : ContDiff ℝ FiniteDirect.order φ
  nearby : ∀ᶠ y in 𝓝 x, Reads u φ y ∧
    IsUnit (fderiv ℝ (fun z => φ (y.val.val,z)) 0)

def here (k : ℕ) : C(Edge k,Disk k) :=
  ⟨Subtype.val,continuous_subtype_val⟩

/-- Face identities and prescribed values and frames on an active set. -/
structure Trace (u : Fin (k+2) → Cell n k) (d : FramedCover n m (Edge k))
    (L : IX m → Set (Edge k)) where
  φ : IX m → View n k
  smooth : ∀ a, ContDiff ℝ FiniteDirect.order (φ a)
  reads : ∀ a x, x ∈ L a → Reads u (φ a) x
  value : ∀ a x, x ∈ L a → φ a (x.val.val,0) = d.v a x
  frame : ∀ a x, x ∈ L a →
    fderiv ℝ (fun z => φ a (x.val.val,z)) 0 = (d.M a x).val
  change : ∀ a b x, x ∈ L a → x ∈ L b →
    ∀ g : Chart (Model n), Shows d a b g x →
      ∀ᶠ p : Edge k × Model n in 𝓝 (x,0),
        φ a (p.1.val.val,p.2) ∈ g.map.source ∧
        g.map (φ a (p.1.val.val,p.2)) = φ b (p.1.val.val,p.2)

/-- A boundary label in the extracted atlas reads a locally fixed label of
the original cover, with the exact frame. Only active points are tested. -/
structure DiskMatch {l : ℕ} (d : FramedCover n m (Edge k))
    (D : FramedCover n l (Disk k)) where
  pick : IX l → Edge k → IX m
  active : ∀ a (x : Edge k), x.val ∈ D.U a → x ∈ d.U (pick a x)
  locally : ∀ a (x : Edge k), x.val ∈ D.U a → ∀ᶠ y in 𝓝 x, pick a y = pick a x
  value : ∀ a (x : Edge k), x.val ∈ D.U a → D.v a x.val = d.v (pick a x) x
  frame : ∀ a (x : Edge k), x.val ∈ D.U a → D.M a x.val = d.M (pick a x) x
  arrow : ∀ a b (x : Edge k), x.val ∈ D.U a → x.val ∈ D.U b →
    D.a a b x.val = d.a (pick a x) (pick b x) x

abbrev DiskTrace (u : Fin (k+2) → Cell n k) (d : FramedCover n m (Disk k))
    (b : Buffer d) :=
  Trace u (d.pull (here k)) (fun i => {x | x.val ∈ b.L i})

structure Sheet (u : Fin (k+2) → Cell n k) {d : FramedCover n m (Disk k)}
    {b : Buffer d} (D : Registry b) where
  F : Parameters (k+1) × Model n → Param n m
  smooth : ContDiff ℝ FiniteDirect.order F
  allowed : ∀ x : Disk k, ∀ z, b.Permitted x (F (x.val,z))
  good : ∀ x : Disk k, Good D x (F (x.val,0))
    (fderiv ℝ (fun z => F (x.val,z)) 0)
  reads : ∀ a (x : Edge k), x.val ∈ interior (b.L a) →
    Reads u ((D.patch x.val).read a ∘ F) x

end FiniteDirect.Recovery
