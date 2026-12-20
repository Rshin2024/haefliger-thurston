import PlaceConclusion
import ThinCompareDirections

/-!
# Relabeling an admissible subfamily by an injection of weighted slots

The target weight pulled back by the injection is at most a fixed
multiple of the source weight. Unused slots carry the identity.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Filter Real
open Assembly.Rates (Dominates)

variable {I J E D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {b : Weight J} {n : ℕ}

structure Relabel (a : Weight I) (b : Weight J) where
  slot : I ↪ J
  bound : ∃ C : ℝ, 0 < C ∧ ∀ i, b.val (slot i) ≤ C * a.val i

namespace Relabel

variable (f : Relabel a b)

def put {X : Type} (x : I → X) (y : J → X) := Function.extend f.slot x y

lemma hit {X : Type} (x : I → X) (y : J → X) (i : I) : f.put x y (f.slot i) = x i :=
  f.slot.injective.extend_apply x y i

lemma miss {X : Type} (x : I → X) (y : J → X) {j : J} (hj : j ∉ range f.slot) :
    f.put x y j = y j := Function.extend_apply' _ _ _ hj

lemma lift_eventual {Q : J → Prop} (h : ∀ᶠ i in cofinite, Q (f.slot i))
    (k : ∀ᶠ j in cofinite, j ∉ range f.slot → Q j) : ∀ᶠ j in cofinite, Q j := by
  filter_upwards [((eventually_cofinite.mp h).image f.slot).compl_mem_cofinite,k] with j hj hk
  by_cases e : j ∈ range f.slot
  · obtain ⟨i,rfl⟩ := e
    exact by_contra fun hn => hj ⟨i,hn,rfl⟩
  exact hk e

def witness (w : Witness a) : Witness b where
  val := f.put w.val b.initial.val
  nonneg j := by
    by_cases e : j ∈ range f.slot
    · obtain ⟨i,rfl⟩ := e
      rw [f.hit]
      exact w.nonneg i
    rw [f.miss _ _ e]
    exact b.initial.nonneg j
  faster M hm := by
    obtain ⟨C,hc,hf⟩ := f.bound
    apply f.lift_eventual
    · filter_upwards [w.faster (M*C) (by positivity)] with i hi
      rw [f.hit]
      exact (mul_le_mul_of_nonneg_left (hf i) hm.le).trans (by rwa [← mul_assoc])
    filter_upwards [b.initial.faster M hm] with j hj
    intro e
    rw [f.miss _ _ e]
    exact hj

lemma witness_apply (w : Witness a) (i : I) : (f.witness w).val (f.slot i) = w.val i :=
  f.hit w.val b.initial.val i

lemma cost {u : J → ℝ} (h : Assembly.Rates.Cost b.val u) :
    Assembly.Rates.Cost a.val (u ∘ f.slot) := by
  obtain ⟨C,hc,hf⟩ := f.bound
  obtain ⟨c,d,hr,hd,k⟩ := h
  refine ⟨c,d*C,hr,mul_nonneg hd hc.le,?_⟩
  intro i
  rw [mul_assoc d C]
  exact (k _).trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
    (mul_le_mul_of_nonneg_left (hf i) hd)) hr)

lemma rate (w : Witness a) {u : I → ℝ} (h : Assembly.Rates.Rapid w.val u) :
    Assembly.Rates.Rapid (f.witness w).val (f.put u 0) := by
  intro M hm
  obtain ⟨C,hc,he⟩ := h M hm
  refine ⟨C,hc,?_⟩
  intro j
  by_cases e : j ∈ range f.slot
  · obtain ⟨i,rfl⟩ := e
    rw [f.witness_apply,f.hit]
    exact he _
  rw [f.miss _ _ e]
  exact mul_nonneg hc (exp_pos _).le

lemma extendField {w : Witness a} {u : I → E → D} (h : Field w u) :
    Field (f.witness w) (f.put u 0) := by
  constructor
  · intro j
    by_cases e : j ∈ range f.slot
    · obtain ⟨i,rfl⟩ := e
      rw [f.hit]
      exact h.smooth _
    rw [f.miss _ _ e]
    exact contDiff_const
  intro k
  obtain ⟨c,hc,he⟩ := h.norm k
  refine ⟨_,f.rate w hc,?_⟩
  intro j
  by_cases e : j ∈ range f.slot
  · obtain ⟨i,rfl⟩ := e
    rw [f.hit,f.hit]
    exact he _
  rw [f.miss _ _ e,f.miss _ _ e]
  exact fun _ => vanished (Eventually.of_forall (fun _ => rfl)) k

lemma extendPlot {w : Witness a} {x : I → Plot (D × P) n} (h : PlotOver w x) :
    PlotOver (f.witness w) (f.put x (fun _ => Plot.constant)) := by
  obtain ⟨g,hg,he⟩ := h.smooth
  obtain ⟨R,hr,hR⟩ := h.supports
  refine ⟨⟨_,f.extendField hg,?_⟩,R,hr,?_⟩
  · apply f.lift_eventual
    · filter_upwards [he] with i hi
      intro t z
      rw [f.hit,f.hit]
      exact hi t z
    refine Eventually.of_forall (fun j hj t z => ?_)
    dsimp only
    rw [f.miss _ _ hj,f.miss _ _ hj,constant_value,move_apply,one_smul,sub_self]
    rfl
  intro j t
  by_cases e : j ∈ range f.slot
  · obtain ⟨i,rfl⟩ := e
    rw [f.witness_apply,f.hit]
    exact hR i t
  rw [f.miss _ _ e,constant_value]
  exact fun _ _ => rfl

end Relabel
end HaefligerThurston.Placement.Linear
