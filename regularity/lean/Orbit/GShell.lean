import Orbit.GManyIterate
import Family.GShellRank
import FiniteDirect.RelationsFinal

/-! # Independent singular classes in the degree above the assumed connectivity range

The lower range supplies fillings of the proper faces of the shells.
Reflection of finite integral relations then preserves the independence
of the center cycles on passing to the actual framed germ space.
-/
noncomputable section
namespace HTOrbit.G
open FiniteOrderTools.FiniteGerms FiniteDirect.Recovery HTNegative.Reverse

theorem shell_fill {d : Shape} (low : Low d) :
    ∀ k ≤ d.n+d.p-1, @FiniteDirect.Recovery.Fill (reg d) d.n k := by
  let _ := reg d
  let y := PlainFiniteHaefliger.basepoint d.n
  intro k hk
  exact boundary_fill (relative _ _) (null_of_plain_pi d.hn y
    (low y k (by have := d.hp; omega)))

theorem independent_singular {d : Shape} (low : Low d)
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

end HTOrbit.G
