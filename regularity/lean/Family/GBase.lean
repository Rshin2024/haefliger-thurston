import Family.Base
import FiniteDirect.TransportBased
import FiniteDirect.TransportHomology
import FiniteDirect.StripBasic
import FiniteCritical.ComponentSource

/-! # The two source models and their common evaluators in every even codimension -/
noncomputable section
namespace HTFamily.G
open FiniteOrderTools Strip
open Critical.Component

abbrev reg (d : ℕ) : FiniteDirect.Regularity := ⟨d⟩

abbrev J (d k : ℕ) := @FiniteTransport.Simplex (reg d) (2*d) k
abbrev P (d k : ℕ) := Critical.Component.Plot (E d) (d+1) k

def joint (d : ℕ) : Strip.Obj := by
  let _ := reg d
  exact {
    simplex := J d
    pull := FiniteTransport.take
    pull_id := FiniteTransport.identity
    pull_comp v w u := (FiniteTransport.composite v w u).symm }

def plots (d : ℕ) : Strip.Obj where
  simplex := P d
  pull v p := p.pull v
  pull_id p := p.pull_id
  pull_comp v w p := (p.pull_comp v w).symm

abbrev vert {k : ℕ} (i : Fin (k+1)) : FiniteTransport.Δ k := stdSimplex.vertex i

variable {d : ℕ}

def Affine {k : ℕ} (w : Fin (k+1) → D d) (t : J d k) : Prop :=
  ∃ p : FiniteTransport.Δ k → D d, t.val = FiniteTransport.ofFamily p ∧
    ∀ s x, p s x = ∑ i, s.val i • (w i x)

def tri (f g : D d) : Fin 3 → D d := ![f*g,g,1]

def forget {k : ℕ} (t : J d k) : P d k := by
  let _ := reg d
  exact {
    val := t.property.perm (vert 0)
    regular := t.property.family (vert 0)
    start := by
      apply Equiv.ext
      intro x
      exact t.property.identity (vert 0) x }

def ratio {k : ℕ} (p : P d k) (i j : Fin (k+1)) : D d :=
  p.val (vert i) * (p.val (vert j))⁻¹

end HTFamily.G
