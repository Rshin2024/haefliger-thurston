import FiniteDirect.Order
import FiniteDirect.RankOneInterpolation
import FiniteDirect.RankOneReverse

/-!
# Connect all vertices by one reference edge and frame interpolation

The initial choice is constant on each of the two orientation classes.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.RankOne
open scoped Topology unitInterval

abbrev hub := showV (reference false)
abbrev Crossing := Path hub (showV (reference true))

def initial (c : Crossing) : ∀ b, Path hub (showV (reference b))
  | false => Path.refl _
  | true => c

def access (c : Crossing) (v : Label 1) : Path hub (showV v) :=
  (initial c (negative v.2)).trans ((joinLabel v).map (showV_cont 1))

lemma access_cont (c : Crossing) :
    Continuous (fun z : Label 1 × I => access c z.1 z.2) := by
  have a := locally_constant (fun b => (initial c b).toContinuousMap)
  have b : Continuous (fun z : Label 1 × I => z.1.2) := continuous_fst.snd
  have h := (a.comp b).eval continuous_snd
  have g := (showV_cont 1).comp joinLabel_cont
  simp only [Function.comp_def] at h g
  exact Path.trans_continuous_family (fun v : Label 1 => initial c (negative v.2)) h
    (fun v => (joinLabel v).map (showV_cont 1)) g

def routes (c : Crossing) : Connector hub := ⟨access c,access_cont c⟩

lemma at_reference (c : Crossing) (b : Bool) :
    ((routes c).path (reference b)).Homotopic (initial c b) := by
  have e : access c (reference b) = (initial c b).trans (Path.refl _) := by
    apply Path.ext
    funext t
    rw [access,Path.trans_apply,Path.trans_apply]
    split
    · exact congrArg (fun j => initial c j _) (negative_normal b)
    · exact congrArg showV (joinLabel_reference b _)
  change (access c (reference b)).Homotopic _
  rw [e]
  exact Path.Homotopic.trans_refl _

lemma respects_at {n : ℕ} {o : Framed n} (C : Connector o)
    (s : FramedString n 1) {u v : Label n} (a : label s 0 = u) (b : label s 1 = v) :
    C.Respects s ↔ ((C.path u).trans ((side s 0 1).cast (congrArg showV a.symm)
      (congrArg showV b.symm))).Homotopic (C.path v) := by
  subst u v
  rfl

def crossing (s : FramedString 1 1) (a : label s 0 = reference false)
    (b : label s 1 = reference true) : Crossing :=
  (side s 0 1).cast (congrArg showV a.symm) (congrArg showV b.symm)

lemma crosses (s : FramedString 1 1) (a : label s 0 = reference false)
    (b : label s 1 = reference true) :
    (routes (crossing s a b)).Respects s := by
  let c := crossing s a b
  apply (respects_at _ _ a b).mpr
  exact ((at_reference c false).hcomp (.refl c)).trans
    ((Path.Homotopic.refl_trans c).trans (at_reference c true).symm)

end FiniteOrderTools.FiniteGerms.RankOne
