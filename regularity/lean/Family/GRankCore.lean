import Family.GShellRank
import Family.GPiTransfer
import Family.GResult
import Family.MHurewicz

/-! # Integral rank from recovery of finite singular relations -/
noncomputable section
namespace HTFamily.G
open FiniteOrderTools FiniteGerms Cardinal
open scoped Topology
variable {d : ℕ} [NeZero d]

theorem pi_independent (x : Space d) (hr : @Reflects (reg d) (2*d) (2*d+1)) :
    ∃ v : (ℕ → Bool) → Additive (π_ (2*d+2) (Space d) x), LinearIndependent ℤ v := by
  let _ := reg d
  let e := PlainFiniteHaefliger.fiberHomeo (2*d)
  have low (i : ℕ) (hi : i < 2*d+2) : Subsingleton (π_ i (Framed (2*d)) (e x)) :=
    (PlainFiniteHaefliger.questionAt_iff (2*d)).mp (through_succ d) (e x) i (by omega)
  exact many_pi (k := 2*d) e x (independent_singular M.independent_family hr)
    (M.hurewicz_surjective (m := 2*d) (e x) low)

theorem rank_of_reflection (x : Space d) (hr : @Reflects (reg d) (2*d) (2*d+1)) :
    Module.rank ℤ (Additive (π_ (2*d+2) (Space d) x)) = 2 ^ ℵ₀ := by
  have hc : #(Additive (π_ (2*d+2) (Space d) x)) ≤ #(ℕ → Bool) :=
    (mk_le_of_injective Additive.toMul.injective).trans_eq
      ((first_cardinal d x).trans M.binary_card.symm)
  exact M.rank_continuum hc (pi_independent x hr)

theorem singular_rank_of_reflection (d : ℕ) [NeZero d]
    (hr : @Reflects (reg d) (2*d) (2*d+1)) :
    Module.rank ℤ ↥((TopCat.toSSet.obj (TopCat.of (@Framed (reg d) (2*d)))).homology
      (ModuleCat.of ℤ ℤ) (2*d+2)) = 2 ^ ℵ₀ := by
  let _ := reg d
  let e := PlainFiniteHaefliger.fiberHomeo (2*d)
  let y := e (origin d)
  have low (i : ℕ) (hi : i < 2*d+2) : Subsingleton (π_ i (Framed (2*d)) y) :=
    (PlainFiniteHaefliger.questionAt_iff (2*d)).mp (through_succ d) y i (by omega)
  obtain ⟨f,hf⟩ := M.hurewicz_surjective (m := 2*d) y low
  apply M.rank_continuum _ (independent_singular M.independent_family hr)
  exact (mk_le_of_surjective hf).trans
    ((mk_le_of_injective Additive.toMul.injective).trans
      ((upper _ _ y).trans_eq M.binary_card.symm))

end HTFamily.G
