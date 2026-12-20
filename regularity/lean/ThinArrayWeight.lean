import AssemblyWitness
import RapidForward

/-!
# Proper weights and common witnesses for thin arrays

Weights and growth use the definitions of the assembly estimates.
A single witness controls both the support shrinkage and all orders of
rapid decay. Taking the pointwise minimum works for any finite list.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Assembly.Rates Filter Real

variable {I J : Type}

structure Weight (I : Type) where
  val : I → ℝ
  positive : ∀ i, 0 < val i
  proper : Proper val

structure Witness (a : Weight I) where
  val : I → ℝ
  nonneg : ∀ i, 0 ≤ val i
  faster : Dominates val a.val

variable {a : Weight I}

def Weight.initial (a : Weight I) : Witness a where
  val i := a.val i * a.val i
  nonneg i := mul_self_nonneg _
  faster M _ := by
    filter_upwards [a.proper.diverge.eventually (eventually_ge_atTop M)] with i hi
    exact mul_le_mul_of_nonneg_right hi (a.positive i).le

lemma Witness.diverge (w : Witness a) : Tendsto w.val cofinite atTop := by
  apply tendsto_atTop_mono' _ _ a.proper.diverge
  filter_upwards [w.faster 1 zero_lt_one] with i hi
  rwa [one_mul] at hi

lemma Witness.proper (w : Witness a) : Proper w.val := by
  intro t
  exact (eventually_cofinite.mp (w.diverge.eventually (eventually_gt_atTop t))).subset
    (fun i hi => not_lt.mpr hi)

def Witness.meet (u v : Witness a) : Witness a where
  val i := min (u.val i) (v.val i)
  nonneg i := le_min (u.nonneg i) (v.nonneg i)
  faster M hm := by
    filter_upwards [u.faster M hm,v.faster M hm] with i hu hv
    exact le_min hu hv

lemma Witness.left (u v : Witness a) : (u.meet v).val ≤ u.val := fun _ => min_le_left _ _
lemma Witness.right (u v : Witness a) : (u.meet v).val ≤ v.val := fun _ => min_le_right _ _

lemma common {X : Type} (s : Finset X) (w : X → Witness a) :
    ∃ v : Witness a, ∀ x ∈ s, v.val ≤ (w x).val := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨a.initial,by simp⟩
  | @insert x s _ ih =>
    obtain ⟨v,hv⟩ := ih
    refine ⟨(w x).meet v,?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Witness.left _ _
    · exact (Witness.right _ _).trans (hv _ hy)

def Weight.pull (a : Weight I) (f : J → I) (h : Tendsto f cofinite cofinite) : Weight J where
  val := a.val ∘ f
  positive _ := a.positive _
  proper t := by
    have e := (a.proper.diverge.comp h).eventually (eventually_gt_atTop t)
    exact (eventually_cofinite.mp e).subset (fun i hi => not_lt.mpr hi)

def Witness.pull (w : Witness a) (f : J → I) (h : Tendsto f cofinite cofinite) :
    Witness (a.pull f h) where
  val := w.val ∘ f
  nonneg _ := w.nonneg _
  faster M hm := h.eventually (w.faster M hm)

lemma Witness.exponential (w : Witness a) : Rapid a.val (fun i => exp (-w.val i)) :=
  w.faster.rapid zero_le_one (fun _ => (one_mul _).symm.le)

end HaefligerThurston.ThinArray
