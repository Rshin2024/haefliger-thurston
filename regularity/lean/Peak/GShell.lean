import Peak.GManyIterate
import Family.GShellRank
import FiniteDirect.RelationsFinal

/-! # Independent singular classes in the first degree above the strict range

The lower range supplies fillings of the proper faces of the shells.
Reflection of finite integral relations then preserves the independence
of the center cycles on passing to the actual framed germ space.
-/
noncomputable section
namespace Peak.G
open FiniteOrderTools.FiniteGerms FiniteDirect.Recovery HTNegative.Reverse

private theorem shell_fill {d : Shape} (low : (d.p-1)*d.d < d.n) :
    ∀ k ≤ d.n+d.p-1, @FiniteDirect.Recovery.Fill (reg d) d.n k := by
  let _ := reg d
  let y := PlainFiniteHaefliger.basepoint d.n
  intro k hk
  have hp := d.hp
  have bound : k ≤ d.n + (d.p-1) := by omega
  exact boundary_fill (relative _ _) (null_of_plain_pi d.hn y
    (HTRange.through d.n (d.d+1) (d.p-1) (Nat.succ_le_succ d.hd) low y k bound))

theorem independent_singular {d : Shape} (low : (d.p-1)*d.d < d.n)
    (h : ManyCycles (joint d) (d.p-1)) :
    ∃ v : (ℕ → Bool) → ↥((TopCat.toSSet.obj (TopCat.of (@Framed (reg d) d.n))).homology
        (ModuleCat.of ℤ ℤ) (d.n+d.p)), LinearIndependent ℤ v := by
  let _ := reg d
  have center := HTFamily.G.many_center (many_free low h)
  have reflect : HTFamily.G.Reflects d.n (d.n+d.p-1) :=
    classify_relations d.n (d.n+d.p-1)
  have H := HTFamily.G.singular_many
    (HTFamily.G.many_from_shell center (shell_fill low) reflect)
  have hp := d.hp
  rw [show d.n+d.p-1+1 = d.n+d.p by omega] at H
  exact H

end Peak.G
