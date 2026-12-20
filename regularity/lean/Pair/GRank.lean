import Pair.GLow
import Pair.GShell
import Pair.GMany
import Mathlib.LinearAlgebra.Dimension.Localization
import Family.GPiTransfer
import Family.GSpaceUpper
import Family.MHurewicz
import Family.MCard
import FiniteDirect.PlainCompare

/-!
# Rank in degree n + 2 for the two-color family

The lower connectivity hypothesis gives Hurewicz surjectivity in degree n + 2.
Lift the independent singular classes and use the cardinal bound for
the cubical homotopy group to bound both ranks from above.
-/
noncomputable section
namespace HTPair.G
open FiniteOrderTools FiniteGerms Cardinal CategoryTheory
open scoped Topology

variable {d : Shape}

theorem rankIndex (d : Shape) : Nontrivial (Fin (d.n+d.p)) :=
  inferInstanceAs (Nontrivial (Fin (d.n+2)))

abbrev Singular (X : Type) [TopologicalSpace X] (k : ℕ) :=
  ↥((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of ℤ ℤ) k)

private theorem sing_rank_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k : ℕ) (e : X ≃ₜ Y) : Module.rank ℤ (Singular X k) = Module.rank ℤ (Singular Y k) := by
  let i : TopCat.of X ≅ TopCat.of Y := TopCat.isoOfHomeo e
  let j := (SSet.homologyFunctor (ModuleCat.of ℤ ℤ) k).mapIso (TopCat.toSSet.mapIso i)
  exact j.toLinearEquiv.rank_eq

private theorem rank_data (low : Low d)
    (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1)) (x : Space d) :
    (∃ v : (ℕ → Bool) → Additive (π_ (d.n+d.p) (Space d) x), LinearIndependent ℤ v) ∧
      Module.rank ℤ (Singular (Space d) (d.n+d.p)) = 2 ^ ℵ₀ := by
  let _ := reg d
  let e := PlainFiniteHaefliger.fiberHomeo d.n
  have van (i : ℕ) (hi : i < d.n+2) : Subsingleton (π_ i (Framed d.n) (e x)) :=
    (PlainFiniteHaefliger.homotopyEquivAt d.n x i).subsingleton_congr.mp (low x i hi)
  have sur := HTFamily.M.hurewicz_surjective (m := d.n) (e x) van
  have many := independent_singular low h
  refine ⟨HTFamily.G.many_pi (k := d.n) e x many sur, (sing_rank_eq _ e).trans ?_⟩
  obtain ⟨f,hf⟩ := sur
  apply HTFamily.M.rank_continuum _ many
  exact (mk_le_of_surjective hf).trans ((mk_le_of_injective Additive.toMul.injective).trans
    ((HTFamily.G.upper d.n (d.n+2) (e x)).trans_eq HTFamily.M.binary_card.symm))

private theorem pi_upper (x : Space d) :
    #(π_ (d.n+d.p) (Space d) x) ≤ 2 ^ ℵ₀ := by
  let _ := reg d
  exact (mk_congr (PlainFiniteHaefliger.homotopyEquivAt d.n x (d.n+d.p))).trans_le
    (HTFamily.G.upper _ _ _)

/-- The first nonzero homotopy group has integral rank continuum. -/
theorem rank (low : Low d) (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1))
    (x : Space d) : Module.rank ℤ (Additive (π_ (d.n+d.p) (Space d) x)) = 2 ^ ℵ₀ :=
  HTFamily.M.rank_continuum
    ((mk_le_of_injective Additive.toMul.injective).trans ((pi_upper x).trans_eq
      HTFamily.M.binary_card.symm)) (rank_data low h x).1

theorem cardinal (low : Low d)
    (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1)) (x : Space d) :
    #(π_ (d.n+d.p) (Space d) x) = 2 ^ ℵ₀ := by
  apply le_antisymm (pi_upper x)
  rw [← rank low h x]
  exact (rank_le_card ℤ (Additive (π_ (d.n+d.p) (Space d) x))).trans
    (mk_le_of_injective Additive.toMul.injective)

/-- A free abelian subgroup on a continuum of generators. -/
theorem free (low : Low d)
    (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1)) (x : Space d) :
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ (d.n+d.p) (Space d) x),
      Function.Injective L := by
  obtain ⟨v,hv⟩ := (rank_data low h x).1
  exact ⟨Finsupp.linearCombination ℤ v,hv⟩

/-- Integral singular homology of the same framed fiber in the same degree. -/
theorem sing_rank (low : Low d)
    (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1)) :
    Module.rank ℤ (Singular (Space d) (d.n+d.p)) = 2 ^ ℵ₀ :=
  (rank_data low h (@PlainFiniteHaefliger.basepoint (reg d) d.n)).2

open scoped TensorProduct nonZeroDivisors

theorem rank_Q {d : Shape} (low : Low d)
    (h : M.IndependentFamily d) (x : Space d) :
    Module.rank ℚ (ℚ ⊗[ℤ] Additive (π_ (d.n+d.p) (Space d) x)) = 2 ^ ℵ₀ := by
  let A := Additive (π_ (d.n+d.p) (Space d) x)
  have step := IsLocalizedModule.rank_eq ℤ⁰ le_rfl (TensorProduct.mk ℤ ℚ A 1)
  have bridge := IsLocalization.rank_eq ℚ ℤ⁰ (N := ℚ ⊗[ℤ] A) le_rfl
  refine bridge.trans (Eq.trans ?_ (rank low (joint_many h) x))
  convert step using 2
  exact Subsingleton.elim _ _

end HTPair.G
