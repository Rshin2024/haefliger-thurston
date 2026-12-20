import Family.MBudget
import Family.MGlue
import Family.AInterface

/-!
# A disjoint collection of tests in the unit ball

A natural number in a slot chooses either the identity pair or one index
of that slot's generator. Forward and inverse displacement budgets are
summable over all slots, independently of these choices.
-/
noncomputable section
namespace HTFamily.M
open Equiv Metric Filter Critical.Shift
open scoped Topology ContDiff

variable {d : ℕ}

def pick (f : Maps d) : ℕ → D d
  | 0 => 1
  | i+1 => f i

structure Layout (d : ℕ) (δ : ℝ) where
  s : ℕ → Set (E d)
  disjoint : Pairwise (fun i j => Disjoint (s i) (s j))
  w : ℕ → ℝ
  pos : ∀ i, 0 < w i
  summ : Summable w
  bound : (∑' i, w i) ≤ min δ 1

variable {δ : ℝ}

structure Tests (L : Layout d δ) where
  f : ℕ → Maps d
  uniform : ∀ i, uniformD (f i)
  supp : ∀ i j, Supported (L.s i) (pick (f i) j)
  size : ∀ i j, Critical.Small (d+1) 1 (L.w i) (pick (f i) j) ∧
    Critical.Small (d+1) 1 (L.w i) (pick (f i) j)⁻¹

structure Batch (d : ℕ) (δ : ℝ) where
  L : Layout d δ
  A : Tests L
  B : Tests L
  Z : ℕ → Weight d
  T : ℕ → Fin 2 → Maps d → Probe d
  experiment : ∀ i, Experiment (A.f i) (B.f i) (Z i) (T i)
  separate : ∀ i j x, pick (A.f i) j x = x ∨ pick (B.f i) j x = x

theorem batch [NeZero d] (h : Generator d) (δ : ℝ) (hδ : 0 < δ) : Nonempty (Batch d δ) := by
  obtain ⟨x,r,hr,hx,hd⟩ := balls (d:=d)
  obtain ⟨t,w,ht,hw,hs,hb,hv⟩ := budget (d:=d) δ hδ
  let L : Layout d δ := ⟨fun i => closedBall (x i) (r i),hd,w,hw,hs,hb⟩
  choose f g hf hg hc Z T hex using fun i => h (x i) (r i) (t i) (hr i) (ht i)
  have make (F : ℕ → Maps d) (ha : ∀ i, uniformD (F i))
      (he : ∀ i n, Critical.Small (d+1) (‖x i‖+r i) (t i) (F i n))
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
        change Critical.Small (d+1) 1 (w i) (1 : D d) ∧ Critical.Small (d+1) 1 (w i) (1 : D d)⁻¹
        rw [inv_one]
        exact ⟨small_one (hw i).le,small_one (hw i).le⟩
      | succ j => exact hv i _ ((he i j).mono (hx i) le_rfl)
  obtain ⟨A,hA⟩ := make f hf (fun i n => (hc i n).1) (fun i n => (hc i n).2.2.1)
  obtain ⟨B,hB⟩ := make g hg (fun i n => (hc i n).2.1) (fun i n => (hc i n).2.2.2.1)
  refine ⟨⟨L,A,B,Z,T,?_,?_⟩⟩
  · rw [hA,hB]
    exact hex
  rw [hA,hB]
  intro i j y
  cases j with
  | zero => exact Or.inl rfl
  | succ j => exact (hc i j).2.2.2.2 y

end HTFamily.M

