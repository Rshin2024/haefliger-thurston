import Orbit.Base
import FiniteDirect.PlainQuestion
import FiniteDirect.TransportBased
import FiniteDirect.TransportHomology
import FiniteDirect.StripBasic
import FiniteCritical.ComponentSource

/-! # The two source models and their common evaluators for the upper bound -/
noncomputable section
namespace HTOrbit.G
open FiniteOrderTools Strip
open Critical.Component

abbrev reg (d : Shape) : FiniteDirect.Regularity := ⟨d.d⟩

abbrev J (d : Shape) (k : ℕ) := @FiniteTransport.Simplex (reg d) d.n k
abbrev P (d : Shape) (k : ℕ) := Critical.Component.Plot (E d) (d.d+1) k

def joint (d : Shape) : Strip.Obj := by
  let _ := reg d
  exact {
    simplex := J d
    pull := FiniteTransport.take
    pull_id := FiniteTransport.identity
    pull_comp v w u := (FiniteTransport.composite v w u).symm }

def plots (d : Shape) : Strip.Obj where
  simplex := P d
  pull v p := p.pull v
  pull_id p := p.pull_id
  pull_comp v w p := (p.pull_comp v w).symm

abbrev vert {k : ℕ} (i : Fin (k+1)) : FiniteTransport.Δ k := stdSimplex.vertex i

variable {d : Shape}

def Affine {k : ℕ} (w : Fin (k+1) → D d) (t : J d k) : Prop :=
  ∃ p : FiniteTransport.Δ k → D d, t.val = FiniteTransport.ofFamily p ∧
    ∀ s x, p s x = ∑ i, s.val i • (w i x)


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

abbrev Colors (d : Shape) := Fin d.p → D d
abbrev Order (d : Shape) := Equiv.Perm (Fin d.p)

def Apart (f : Colors d) : Prop :=
  ∀ i j, i ≠ j → ∀ x, f i x = x ∨ f j x = x

/-- At a moved point the active factor occurs exactly up to its place
in the order. All other factors are the identity there. -/
structure Corners (f : Colors d) where
  v : Order d → Fin (d.p+1) → D d
  fixed : ∀ x, (∀ i, f i x = x) → ∀ σ j, v σ j x = x
  moved : ∀ x i, f i x ≠ x → ∀ σ j,
    v σ j x = if j.val ≤ (σ.symm i).val then f i x else x

abbrev Space (d : Shape) := @PlainFiniteHaefliger.Framed (reg d) d.n

end HTOrbit.G
