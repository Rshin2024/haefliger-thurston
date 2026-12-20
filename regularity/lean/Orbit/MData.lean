import Orbit.MBudget
import Orbit.MGlue
import Orbit.AFlatDefs

/-!
# A disjoint collection of tests in the unit ball

A natural number in a slot chooses either the identity tuple or one index
of that slot's generator. Forward and inverse displacement budgets are
summable over all slots, independently of these choices.
-/
noncomputable section
namespace HTOrbit.M
open Equiv Metric Filter Critical.Shift
open scoped Topology ContDiff

variable {d : Shape}

def pick (f : Maps d) : ℕ → D d
  | 0 => 1
  | i+1 => f i

structure Layout (d : Shape) (δ : ℝ) where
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
  size : ∀ i j, Critical.Small (d.d+1) 1 (L.w i) (pick (f i) j) ∧
    Critical.Small (d.d+1) 1 (L.w i) (pick (f i) j)⁻¹

/-- Every color uses the same choice of option at each slot. -/
structure Batch (d : Shape) (δ : ℝ) where
  L : Layout d δ
  A : Fin d.p → Tests L
  separate : ∀ a b, a ≠ b → ∀ i j x,
    pick ((A a).f i) j x = x ∨ pick ((A b).f i) j x = x

def Produces (d : Shape) (P : (Fin d.p → Maps d) → Prop) : Prop :=
  ∀ (x : E d) (r ε : ℝ), 0 < r → 0 < ε →
    ∃ f : Fin d.p → Maps d, (∀ a, uniformD (f a)) ∧
      (∀ a n, Critical.Small (d.d+1) (‖x‖+r) ε (f a n) ∧ Supported (closedBall x r) (f a n)) ∧
      (∀ a b, a ≠ b → ∀ n y, f a n y = y ∨ f b n y = y) ∧ P f

theorem batch {P : (Fin d.p → Maps d) → Prop} (h : Produces d P)
    (δ : ℝ) (hδ : 0 < δ) : ∃ Z : Batch d δ, ∀ i, P (fun a => (Z.A a).f i) := by
  obtain ⟨x,r,hr,hx,hd⟩ := balls (d:=d)
  obtain ⟨t,w,ht,hw,hs,hb,hv⟩ := budget (d:=d) δ hδ
  let L : Layout d δ := ⟨fun i => closedBall (x i) (r i),hd,w,hw,hs,hb⟩
  choose f hf hc hsep hex using fun i => h (x i) (r i) (t i) (hr i) (ht i)
  let A : Fin d.p → Tests L := fun a => {
    f := fun i => f i a
    uniform := fun i => hf i a
    supp := by
      intro i j
      cases j with
      | zero => exact Supported.one _
      | succ j => exact (hc i a j).2
    size := by
      intro i j
      cases j with
      | zero =>
        change Critical.Small (d.d+1) 1 (w i) (1 : D d) ∧ Critical.Small (d.d+1) 1 (w i) (1 : D d)⁻¹
        rw [inv_one]
        exact ⟨small_one (hw i).le,small_one (hw i).le⟩
      | succ j => exact hv i _ ((hc i a j).1.mono (hx i) le_rfl) }
  refine ⟨⟨L,A,?_⟩,hex⟩
  intro a b hab i j y
  cases j with
  | zero => exact Or.inl rfl
  | succ j => exact hsep i a b hab j y

end HTOrbit.M
