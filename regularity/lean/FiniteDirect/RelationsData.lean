import FiniteDirect.Cylinder
import FiniteDirect.AboveSing

/-!
# Compact parameter spaces with marked boundary copies

The first block of coordinates describes a finite collection of glued
singular simplices. Each marked sphere lives at a separate coordinate
vector of the second block. The final block records its usual simplex
coordinates.
-/
noncomputable section
namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff unitInterval

abbrev Space (J ι : Type) (k : ℕ) := (J → ℝ) × (ι → ℝ) × Parameters (k+1)

open Classical in
def axis {ι : Type} (c : ι) : ι → ℝ := fun i => if i = c then 1 else 0

@[simp] lemma axis_self {ι : Type} (c : ι) : axis c c = 1 := by simp [axis]
lemma axis_ne {ι : Type} {i c : ι} (h : i ≠ c) : axis c i = 0 := by simp [axis,h]

def edge {J ι : Type} {k : ℕ} (c : ι) (t : Parameters (k+1)) : Space J ι k :=
  (0,axis c,t)

structure Board (J ι : Type) (k : ℕ) where
  carrier : Set (Space J ι k)
  compact : IsCompact carrier
  ends : ∀ c (x : Edge k), edge c x.val.val ∈ carrier

abbrev X {J ι : Type} {k : ℕ} (B : Board J ι k) := ↥B.carrier

variable {J ι : Type} {k : ℕ}

instance (B : Board J ι k) : CompactSpace (X B) := isCompact_iff_compactSpace.mp B.compact

def inc (B : Board J ι k) (c : ι) : C(Edge k,X B) :=
  ⟨fun x => ⟨edge c x.val.val,B.ends c x⟩,
    (continuous_const.prodMk (continuous_const.prodMk
      continuous_id.subtype_val.subtype_val)).subtype_mk _⟩

def Extends (B : Board J ι k) : Prop :=
  ∀ (Z : Type) [TopologicalSpace Z] (z : Z) (H : ι → C(Edge k × I,Z)),
    (∀ c x, H c (x,1) = z) → ∃ G : C(X B,Z), ∀ c x, G (inc B c x) = H c (x,0)

abbrev Family [FiniteDirect.Regularity] (ι : Type) (n k : ℕ) := ι → Fin (k+2) → Cell n k
abbrev CV (J ι : Type) (n k : ℕ) := Space J ι k × Model n → Model n

def coord {B : Board J ι k} (x : X B) : Space J ι k := x.val

theorem coord_cont (B : Board J ι k) : Continuous (coord (B:=B)) := continuous_subtype_val

theorem coord_inj (B : Board J ι k) : Function.Injective (coord (B:=B)) := Subtype.val_injective

def endview {n : ℕ} (φ : CV J ι n k) (c : ι) : View n k :=
  fun p => φ (edge c p.1,p.2)

variable [FiniteDirect.Regularity] [Fintype J] [Fintype ι] {n m l : ℕ}

structure Match (B : Board J ι k) (c : ι) (d : FramedCover n m (Edge k)) (D : FramedCover n l (X B)) where
  pick : IX l → Edge k → IX m
  active : ∀ a x, inc B c x ∈ D.U a → x ∈ d.U (pick a x)
  locally : ∀ a x, inc B c x ∈ D.U a → ∀ᶠ y in 𝓝 x, pick a y = pick a x
  value : ∀ a x, inc B c x ∈ D.U a → D.v a (inc B c x) = d.v (pick a x) x
  frame : ∀ a x, inc B c x ∈ D.U a → D.M a (inc B c x) = d.M (pick a x) x
  arrow : ∀ a b x, inc B c x ∈ D.U a → inc B c x ∈ D.U b →
    D.a a b (inc B c x) = d.a (pick a x) (pick b x) x

structure Lift (B : Board J ι k) (u : Family ι n k) (d : FramedCover n m (X B)) (b : Buffer d) where
  φ : IX m → CV J ι n k
  smooth : ∀ a, ContDiff ℝ FiniteDirect.order (φ a)
  reads : ∀ c a x, inc B c x ∈ b.L a → Reads (u c) (endview (φ a) c) x
  value : ∀ c a x, inc B c x ∈ b.L a → φ a (coord (inc B c x),0) = d.v a (inc B c x)
  frame : ∀ c a x, inc B c x ∈ b.L a →
    fderiv ℝ (fun z => φ a (coord (inc B c x),z)) 0 = (d.M a (inc B c x)).val
  change : ∀ c a b' x, inc B c x ∈ b.L a → inc B c x ∈ b.L b' →
    ∀ g : Chart (Model n), Shows (d.pull (inc B c)) a b' g x →
      ∀ᶠ p : Edge k × Model n in 𝓝 (x,0),
        φ a (coord (inc B c p.1),p.2) ∈ g.map.source ∧
        g.map (φ a (coord (inc B c p.1),p.2)) = φ b' (coord (inc B c p.1),p.2)

structure Sheet (B : Board J ι k) (u : Family ι n k) {d : FramedCover n m (X B)} {b : Buffer d}
    (D : Registry b) where
  F : Space J ι k × Model n → Param n m
  smooth : ContDiff ℝ FiniteDirect.order F
  allowed : ∀ x : X B, ∀ z, b.Permitted x (F (coord x,z))
  good : ∀ x : X B, Good D x (F (coord x,0))
    (fderiv ℝ (fun z => F (coord x,z)) 0)
  reads : ∀ c a x, inc B c x ∈ interior (b.L a) →
    Reads (u c) (endview ((D.patch (inc B c x)).read a ∘ F) c) x

end FiniteDirect.Recovery.Relations

