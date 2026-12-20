import Peak.GShell
import Family.GPiTransfer
import Family.GSpaceUpper
import Family.MHurewicz
import Family.MCard
import FiniteDirect.PlainCompare

/-!
# Integral rank at the first degree beyond the strict lower range

The lower range makes the Hurewicz map onto in the indicated degree.
Lift the independent singular classes and use the cardinal bound for
the cubical homotopy group to bound both ranks from above.
-/
noncomputable section
namespace Peak.G
open FiniteOrderTools FiniteGerms Cardinal CategoryTheory
open scoped Topology

variable {d : Shape}

instance rankIndex (d : Shape) : Nontrivial (Fin (d.n+d.p)) := by
  have hp := d.hp
  exact ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e => Nat.zero_ne_one (congrArg Fin.val e)⟩⟩

abbrev Singular (X : Type) [TopologicalSpace X] (k : ℕ) :=
  ↥((TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of ℤ ℤ) k)

private theorem sing_rank_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (k : ℕ) (e : X ≃ₜ Y) : Module.rank ℤ (Singular X k) = Module.rank ℤ (Singular Y k) := by
  let i : TopCat.of X ≅ TopCat.of Y := TopCat.isoOfHomeo e
  let j := (SSet.homologyFunctor (ModuleCat.of ℤ ℤ) k).mapIso (TopCat.toSSet.mapIso i)
  exact j.toLinearEquiv.rank_eq

private theorem lift_rank {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {k : ℕ} [Nontrivial (Fin k)] (hk : 2 ≤ k) (e : X ≃ₜ Y) (x : X)
    (low : ∀ i < k, Subsingleton (π_ i X x))
    (upper : #(π_ k Y (e x)) ≤ 2 ^ ℵ₀)
    (many : ∃ v : (ℕ → Bool) → Singular Y k, LinearIndependent ℤ v) :
    (∃ v : (ℕ → Bool) → Additive (π_ k X x), LinearIndependent ℤ v) ∧
      Module.rank ℤ (Singular X k) = 2 ^ ℵ₀ := by
  rcases k with _ | (_ | m)
  · omega
  · omega
  have van (i : ℕ) (hi : i < m+2) : Subsingleton (π_ i Y (e x)) :=
    (PlainFiniteHaefliger.onHomotopy e x i).subsingleton_congr.mp (low i hi)
  have sur := HTFamily.M.hurewicz_surjective (m := m) (e x) van
  refine ⟨HTFamily.G.many_pi e x many sur, (sing_rank_eq _ e).trans ?_⟩
  obtain ⟨f,hf⟩ := sur
  apply HTFamily.M.rank_continuum _ many
  exact (mk_le_of_surjective hf).trans ((mk_le_of_injective Additive.toMul.injective).trans
    (upper.trans_eq HTFamily.M.binary_card.symm))

private theorem rank_data (low : (d.p-1)*d.d < d.n)
    (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1)) (x : Space d) :
    (∃ v : (ℕ → Bool) → Additive (π_ (d.n+d.p) (Space d) x), LinearIndependent ℤ v) ∧
      Module.rank ℤ (Singular (Space d) (d.n+d.p)) = 2 ^ ℵ₀ := by
  let _ := reg d
  let e := PlainFiniteHaefliger.fiberHomeo d.n
  have hp := d.hp
  have van (i : ℕ) (hi : i < d.n+d.p) : Subsingleton (π_ i (Space d) x) :=
    HTRange.through d.n (d.d+1) (d.p-1) (Nat.succ_le_succ d.hd) low x i (by omega)
  exact lift_rank (k := d.n+d.p) (by omega) e x van
    (HTFamily.G.upper d.n (d.n+d.p) (e x)) (independent_singular low h)

private theorem pi_upper (x : Space d) :
    #(π_ (d.n+d.p) (Space d) x) ≤ 2 ^ ℵ₀ := by
  let _ := reg d
  exact (mk_congr (PlainFiniteHaefliger.homotopyEquivAt d.n x (d.n+d.p))).trans_le
    (HTFamily.G.upper _ _ _)

/-- The first nonzero homotopy group has integral rank continuum. -/
theorem rank (low : (d.p-1)*d.d < d.n) (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1))
    (x : Space d) : Module.rank ℤ (Additive (π_ (d.n+d.p) (Space d) x)) = 2 ^ ℵ₀ :=
  HTFamily.M.rank_continuum
    ((mk_le_of_injective Additive.toMul.injective).trans ((pi_upper x).trans_eq
      HTFamily.M.binary_card.symm)) (rank_data low h x).1

theorem cardinal (low : (d.p-1)*d.d < d.n)
    (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1)) (x : Space d) :
    #(π_ (d.n+d.p) (Space d) x) = 2 ^ ℵ₀ := by
  apply le_antisymm (pi_upper x)
  rw [← rank low h x]
  exact (rank_le_card ℤ (Additive (π_ (d.n+d.p) (Space d) x))).trans
    (mk_le_of_injective Additive.toMul.injective)

/-- A free abelian subgroup on a continuum of generators. -/
theorem free (low : (d.p-1)*d.d < d.n)
    (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1)) (x : Space d) :
    ∃ L : ((ℕ → Bool) →₀ ℤ) →ₗ[ℤ] Additive (π_ (d.n+d.p) (Space d) x),
      Function.Injective L := by
  obtain ⟨v,hv⟩ := (rank_data low h x).1
  exact ⟨Finsupp.linearCombination ℤ v,hv⟩

/-- Integral singular homology of the same framed fiber in the same degree. -/
theorem sing_rank (low : (d.p-1)*d.d < d.n)
    (h : HTNegative.Reverse.ManyCycles (joint d) (d.p-1)) :
    Module.rank ℤ (Singular (Space d) (d.n+d.p)) = 2 ^ ℵ₀ :=
  (rank_data low h (@PlainFiniteHaefliger.basepoint (reg d) d.n)).2

end Peak.G
