import HigherRealDerive

/-!
# The polynomial normal symbols are sufficient

The unbounded homogeneous decomposition and the entire representation
calculation are conclusions. The remaining symbol hypothesis is a single
linear map to an ordinary polynomial ring with the usual derivations on
its variables and inert Laurent coefficients.
-/

noncomputable section
namespace HaefligerThurston.Rank.Weyl
open Matrix Module HaefligerThurston.HigherReal

variable {R J A M : Type} [Fintype R] [DecidableEq R] [Fintype J] [DecidableEq J]
    [CommRing A] [AddCommGroup M] [Module ℝ M]
    {r i : ℕ} (W : Weyl R J A M) (q : Pivot R J r)

abbrev Labels (q : Pivot R J r) (i k : ℕ) := Label (Other q.col) (Fin i) (Fin k)

abbrev shape (q : Pivot R J r) (i k : ℕ) :=
  profile (id : Labels q i k → Labels q i k)

/-- Here i is the chain degree. Tensors with inert upper variables and
directions can include them in S as independent polynomial markers.
The active anchor derivative and direction columns number k. -/
structure Symbols (i : ℕ) where
  S : Type
  [ring : CommRing S]
  [domain : IsDomain S]
  [alg : Algebra ℝ S]
  k : ℕ
  parameter : Fin i → S
  symbol : M →ₗ[ℝ] Poly (Labels q i k) (Lower q) S
  detect : ∀ v, symbol v = 0 → v ∈ discarded (W.C q)
  action : ∀ X e v, symbol (W.combined q X e v) =
    polynomialCurrent (shape q i k).std (shape q i k).owner parameter X e (symbol v)

attribute [local instance] Symbols.ring Symbols.domain Symbols.alg

namespace Symbols
variable {W q} (P : W.Symbols q i)

abbrev component (k : Labels q i P.k → ℕ) := profile (columns k)

/-- One simultaneous lift of every homogeneous component. -/
def arrays : W.Polynomials q i where
  S := P.S
  parameter := P.parameter
  K := Labels q i P.k → ℕ
  degree := degree
  duals _ := P.k
  col := columns
  coeff k := ((lift k).restrictScalars ℝ).comp P.symbol
  finite v _ := by
    obtain ⟨s,hs⟩ := slice_finite (P.symbol v)
    refine ⟨s,fun k hk => ?_⟩
    exact (expand_vanishes (P.component k) _).mp (hs k hk)
  detect v h := by
    apply P.detect v
    exact slice_detect _ fun k => (expand_vanishes (P.component k) _).mpr (h k)
  action k X e v := by
    apply (expand_vanishes (P.component k) _).mp
    rw [map_sub,sub_eq_zero,expand_current]
    change slice k (P.symbol (W.combined q X e v)) =
      polynomialCurrent (shape q i P.k).std (shape q i P.k).owner P.parameter X e
        (slice k (P.symbol v))
    rw [P.action,slice_current]

end Symbols

/-- The explicit rank obstruction for ordinary polynomial symbol modules.
No homogeneous lifts, finite matrix models or determinant exclusions are
part of the hypotheses. -/
theorem exact_of_symbols (h : Fintype.card J + i < Fintype.card R)
    (symbols : ∀ (s : ℕ) (p : Pivot R J s), Nonempty (W.Symbols p i)) :
    W.Z ≤ W.B := by
  apply W.exact_of_polynomials h
  intro s p
  obtain ⟨P⟩ := symbols s p
  exact ⟨P.arrays⟩

end HaefligerThurston.Rank.Weyl
