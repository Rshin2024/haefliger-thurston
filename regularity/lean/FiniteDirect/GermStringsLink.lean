import FiniteDirect.Order
import FiniteDirect.GermNerve
import FiniteDirect.GermContinuous

/-!
# Typed composable arrows

Each arrow carries its two prescribed endpoints. This lets all
compositions in the reconstruction be formed only on compatible
pairs, with the order and laws of GermCompose.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology
namespace Nerve

variable {k m : ℕ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

variable {u v w x : E}

structure Link (u v : E) where
  val : Arrow E
  start : src val = u
  finish : tgt val = v

namespace Link

lemma ext {a b : Link u v} (h : a.val = b.val) : a = b := by
  cases a
  cases b
  congr

def stay (u : E) : Link u u := ⟨unit u,rfl,rfl⟩

def rev (a : Link u v) : Link v u :=
  ⟨inverse a.val,(src_inverse _).trans a.finish,(tgt_inverse _).trans a.start⟩

def follow (a : Link u v) (b : Link v w) : Link u w :=
  ⟨comp a.val b.val (a.finish.trans b.start.symm),
    (src_comp ..).trans a.start,(tgt_comp ..).trans b.finish⟩

lemma witness (a : Link u v) (b : Link v w) :
    RepresentsProduct a.val b.val (a.follow b).val :=
  comp_prop _ _ (a.finish.trans b.start.symm)

lemma assoc (a : Link u v) (b : Link v w) (c : Link w x) :
    (a.follow b).follow c = a.follow (b.follow c) :=
  ext (FiniteGerms.assoc _ _ _ (a.finish.trans b.start.symm) (b.finish.trans c.start.symm))

lemma stay_follow (a : Link u v) : (stay u).follow a = a := by
  obtain ⟨a,rfl,rfl⟩ := a
  exact ext (unit_comp _)

lemma follow_rev (a : Link u v) : a.follow a.rev = stay u := by
  obtain ⟨a,rfl,rfl⟩ := a
  exact ext (comp_inverse _)

lemma rev_follow (a : Link u v) : a.rev.follow a = stay v := by
  obtain ⟨a,rfl,rfl⟩ := a
  exact ext (inverse_comp _)

def ratio (a : Link u v) (b : Link u w) := a.rev.follow b

lemma ratio_self (a : Link u v) : a.ratio a = stay v := rev_follow a

lemma ratio_follow (a : Link u v) (b : Link v w) : a.ratio (a.follow b) = b := by
  rw [ratio,←assoc,rev_follow,stay_follow]

lemma ratio_product (a : Link u v) (b : Link u w) (c : Link u x) :
    (a.ratio b).follow (b.ratio c) = a.ratio c := by
  unfold ratio
  rw [assoc,←assoc b,follow_rev,stay_follow]

lemma ratio_witness (a : Link u v) (b : Link u w) (c : Link u x) :
    RepresentsProduct (a.ratio b).val (b.ratio c).val (a.ratio c).val := by
  rw [←ratio_product a b c]
  exact witness _ _

variable {X : Type} [TopologicalSpace X] {p q r : X → E}

lemma follow_cont {a : ∀ t, Link (p t) (q t)} {b : ∀ t, Link (q t) (r t)}
    (ha : Continuous (fun t => (a t).val)) (hb : Continuous (fun t => (b t).val)) :
    Continuous (fun t => ((a t).follow (b t)).val) :=
  continuous_comp ha hb (fun t => (a t).finish.trans (b t).start.symm)

lemma ratio_cont {a : ∀ t, Link (p t) (q t)} {b : ∀ t, Link (p t) (r t)}
    (ha : Continuous (fun t => (a t).val)) (hb : Continuous (fun t => (b t).val)) :
    Continuous (fun t => ((a t).ratio (b t)).val) :=
  follow_cont (a:=fun t => (a t).rev) (continuous_inverse.comp ha) hb

end Link

end Nerve
end FiniteOrderTools.FiniteGerms
