import Disproof.MBalls
import Disproof.MBudget
import Disproof.MGlue
import Disproof.CInterface

/-!
# A disjoint collection of tests in the unit disk

A natural number in a slot chooses either the identity pair or one index
of that slot's generator. Forward and inverse displacement budgets are
summable over all slots, independently of these choices.
-/
noncomputable section
namespace HTNegative.M
open Equiv Metric Filter Critical.Shift
open scoped Topology ContDiff

def pick (f : Maps) : ℕ → D
  | 0 => 1
  | i+1 => f i

structure Layout (δ : ℝ) where
  s : ℕ → Set E
  disjoint : Pairwise (fun i j => Disjoint (s i) (s j))
  w : ℕ → ℝ
  pos : ∀ i, 0 < w i
  summ : Summable w
  bound : (∑' i, w i) ≤ min δ 1

variable {δ : ℝ}

structure Tests (L : Layout δ) where
  f : ℕ → Maps
  uniform : ∀ i, uniformD (f i)
  supp : ∀ i j, Supported (L.s i) (pick (f i) j)
  size : ∀ i j, Critical.Small 2 1 (L.w i) (pick (f i) j) ∧
    Critical.Small 2 1 (L.w i) (pick (f i) j)⁻¹

structure Batch (δ : ℝ) where
  L : Layout δ
  A : Tests L
  B : Tests L
  u : ℕ → Seq
  v : ℕ → Seq
  waves : ∀ i, Waves (u i) (v i)
  near : ∀ i, Near (A.f i) (B.f i) (u i) (v i)
  separate : ∀ i j x, pick (A.f i) j x = x ∨ pick (B.f i) j x = x

theorem batch (h : Generator) (δ : ℝ) (hδ : 0 < δ) : Nonempty (Batch δ) := by
  obtain ⟨x,r,hr,hx,hd⟩ := balls
  obtain ⟨t,w,ht,hw,hs,hb,hv⟩ := budget δ hδ
  let L : Layout δ := ⟨fun i => closedBall (x i) (r i),hd,w,hw,hs,hb⟩
  choose f g u v hf hg hc hu hnear using fun i => h (x i) (r i) (t i) (hr i) (ht i)
  have make (F : ℕ → Maps) (ha : ∀ i, uniformD (F i))
      (he : ∀ i n, Critical.Small 2 (‖x i‖+r i) (t i) (F i n))
      (hj : ∀ i n, Supported (L.s i) (F i n)) :
      ∃ A : Tests L, A.f = F := by
    refine ⟨⟨F,ha,?_,?_⟩, rfl⟩
    · intro i j
      cases j with
      | zero => exact Supported.one _
      | succ j => exact hj i j
    · intro i j
      cases j with
      | zero =>
        change Critical.Small 2 1 (w i) (1 : D) ∧ Critical.Small 2 1 (w i) (1 : D)⁻¹
        rw [inv_one]
        exact ⟨small_one (hw i).le,small_one (hw i).le⟩
      | succ j => exact hv i _ ((he i j).mono (hx i) le_rfl)
  obtain ⟨A,hA⟩ := make f hf (fun i n => (hc i n).1) (fun i n => (hc i n).2.2.1)
  obtain ⟨B,hB⟩ := make g hg (fun i n => (hc i n).2.1) (fun i n => (hc i n).2.2.2.1)
  refine ⟨⟨L,A,B,u,v,hu,?_,?_⟩⟩
  · rw [hA,hB]
    exact hnear
  rw [hA,hB]
  intro i j y
  cases j with
  | zero => exact Or.inl rfl
  | succ j => exact (hc i j).2.2.2.2 y

end HTNegative.M
