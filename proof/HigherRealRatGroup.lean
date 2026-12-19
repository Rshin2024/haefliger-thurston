import HigherRealRatShift

/-!
# Discrete group acyclicity of polynomial functions

We combine the rational translation calculation and the normal-subgroup
dimension shift. The coefficient functions are polynomial, while group
cochains themselves are completely unrestricted.
-/

noncomputable section
namespace HaefligerThurston.RationalCE
open Hopf Homogeneous

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {ts : Terms}

abbrev GroupOf (ha : AssociativeOn ts L) := Exp ts L ha

lemma exp_ext (ha : AssociativeOn ts L) {g h : GroupOf ha} (e : g.log = h.log) : g = h :=
  congrArg Exp.mk e

def action [FiniteDimensional ℚ L] (ha : AssociativeOn ts L) : Motion (GroupOf ha) (P L) where
  tr g := left ts g.log
  unit := left_zero ts
  mul g h := left_mul ha h.log g.log

namespace Fiber
variable (F : Fiber L M) (ha : AssociativeOn ts L)

def incl : Line →* GroupOf ha :=
  MonoidHom.mk' (fun a => ⟨a.toAdd • F.x⟩) (by
    intro a b
    apply exp_ext ha
    change (a.toAdd+b.toAdd) • F.x = law ts (a.toAdd • F.x) (b.toAdd • F.x)
    rw [law_add (by rw [smul_lie,lie_smul,lie_self,smul_zero,smul_zero]),add_smul])

def proj : GroupOf ha →* GroupOf (F.assoc ha) :=
  (Exp.stage ha).map (Exp.stage (F.assoc ha)) F.p

lemma proj_apply (g : GroupOf ha) : (F.proj ha g).log = F.p g.log := rfl

def extension : Extension Line (GroupOf ha) (GroupOf (F.assoc ha)) where
  j := F.incl ha
  p := F.proj ha
  s g := ⟨F.s g.log⟩
  inj := by
    intro a b h
    have he : a.toAdd • F.x = b.toAdd • F.x := congrArg Exp.log h
    exact Multiplicative.toAdd.injective (smul_left_injective ℚ F.nz he)
  ps g := exp_ext _ (F.ps g.log)
  ker g := by
    constructor
    · intro e
      have h : F.p g.log = 0 := congrArg Exp.log e
      obtain ⟨t,ht⟩ := (F.ker _).mp h
      exact ⟨Multiplicative.ofAdd t,exp_ext _ ht⟩
    · rintro ⟨a,rfl⟩
      apply exp_ext _
      change F.p (a.toAdd • F.x) = 0
      rw [map_smul,F.px,smul_zero]

variable [FiniteDimensional ℚ L] [FiniteDimensional ℚ M]

omit [FiniteDimensional ℚ M] in
lemma incl_action (a : Line) (f : P L) (z : L) :
    ((action ha).tr ((F.extension ha).j a) f).val z = f.val (z + a.toAdd • F.x) := by
  change f.val (law ts (a.toAdd • F.x) z) = _
  rw [law_add (by rw [smul_lie,← lie_skew,F.central,neg_zero,smul_zero]),add_comm]

omit [FiniteDimensional ℚ M] in
lemma along : (action ha).along (F.extension ha).j = translate F.x := by
  have he : ((action ha).along (F.extension ha).j).tr = (translate F.x).tr := by
    funext a
    apply LinearMap.ext
    intro f;ext z
    exact F.incl_action ha a f z
  exact (by
    generalize (action ha).along (F.extension ha).j = U at *
    generalize translate F.x = V at *
    cases U;cases V
    simp only at he
    cases he;rfl)

def fixed : Fixed (F.extension ha) (action ha) (action (F.assoc ha)) where
  back := change (IsMap.lin F.p.toLinearMap)
  front := change (IsMap.lin F.s)
  retract b := P_ext fun y => congrArg b.val (F.ps y)
  fixed := by
    intro a h
    ext z
    obtain ⟨t,ht⟩ := F.diff z
    change a.val (F.s (F.p z)) = a.val z
    rw [ht]
    have he := F.incl_action ha (Multiplicative.ofAdd t) a z
    rw [h] at he
    exact he.symm
  equiv := by
    intro g b
    ext z
    exact congrArg b.val (law_hom F.p g.log z ts)

end Fiber

theorem group_acyclic [FiniteDimensional ℚ L] [LieRing.IsNilpotent L]
    (ha : AssociativeOn ts L) (n : ℕ) : (action ha).Acyclic (n+1) := by
  revert ha
  apply fiber_induction (Q := fun L _ _ _ =>
    ∀ ha : AssociativeOn ts L, (action ha).Acyclic (n+1)) _ _ L
  · intro V _ _ _ _ ha f _ hc
    have he := ins_δ (1 : GroupOf ha) f
    rw [hc,map_zero,eq_comm,sub_eq_zero] at he
    refine ⟨_,?_,he.symm⟩
    intro g
    rw [show g = 1 from exp_ext ha (Subsingleton.elim _ _), Motion.move_one]
  · intro V W _ _ _ _ _ _ F ih ha
    apply (F.fixed ha).acyclic _ (ih _)
    intro k
    rw [F.along ha]
    exact translate_acyclic F.nz k

end HaefligerThurston.RationalCE
