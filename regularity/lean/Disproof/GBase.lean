import Disproof.Defs
import FiniteDirect.TransportBased
import FiniteDirect.TransportHomology
import FiniteDirect.StripBasic
import FiniteCritical.ComponentSource

/-! # The two source models and their common evaluators in codimension two -/
noncomputable section
namespace HTNegative.G
open FiniteOrderTools Strip
open Critical.Component
open FiniteTransport

scoped instance orderTwo : FiniteDirect.Regularity := ⟨1⟩

abbrev J (k : ℕ) := FiniteTransport.Simplex 2 k
abbrev P (k : ℕ) := Critical.Component.Plot HTNegative.E 2 k

def joint : Strip.Obj where
  simplex := J
  pull := FiniteTransport.take
  pull_id := FiniteTransport.identity
  pull_comp v w u := (FiniteTransport.composite v w u).symm

def plots : Strip.Obj where
  simplex := P
  pull v p := p.pull v
  pull_id p := p.pull_id
  pull_comp v w p := (p.pull_comp v w).symm

abbrev vert {k : ℕ} (i : Fin (k+1)) : FiniteTransport.Δ k := stdSimplex.vertex i

def Affine {k : ℕ} (w : Fin (k+1) → D) (t : J k) : Prop :=
  ∃ p : FiniteTransport.Δ k → D, t.val = FiniteTransport.ofFamily p ∧
    ∀ s x, p s x = ∑ i, s.val i • (w i x)

def tri (f g : D) : Fin 3 → D := ![f*g,g,1]

def forget {k : ℕ} (t : J k) : P k where
  val := t.property.perm (vert 0)
  regular := t.property.family (vert 0)
  start := by
    apply Equiv.ext
    intro x
    exact t.property.identity (vert 0) x

def ratio {k : ℕ} (p : P k) (i j : Fin (k+1)) : D :=
  p.val (vert i) * (p.val (vert j))⁻¹

end HTNegative.G

