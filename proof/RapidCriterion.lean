import RapidInitial
import SlotEvolution

/-! A criterion for degree-two integral homology of the actual discrete
smooth plane group. The geometric packing, shifts, and extraction of
common support and grid factorizations are all supplied here. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Shifts
open HaefligerThurston.Summation HaefligerThurston.Slots
open Filter Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure RuleAt (w : Table (Diff E)) (p : Row → Prop) (D : Set E) where
  rule : Rule
  s : Start
  z : rule.Alphabet → Row → Diff E
  aux : ∀ t, station s (activeVars p z t) ∈ arrays D
  old : ∀ i, p i → ∀ k < rule.width, w.pair i (s i+k) =
    instantiate rule.before (fun x => z x i) k
  new : ∀ i, p i → ∀ k < rule.width, w.next.pair i (s i+k) =
    instantiate rule.after (fun x => z x i) k
  outside : ∀ i, p i → ∀ j, ¬ Band s rule.width i j → w.pair i j = w.next.pair i j

structure Rewritten {m : ℕ} (u : Initial E m) (D : Set E) where
  w : Table (Diff E)
  a : w.a ∈ arrays D
  b : w.b ∈ arrays D
  prefixes : w.u ∈ arrays D
  pad : ∀ ν j, m ≤ j → w.pair (ν,0) j = (1,1)
  closes : ∀ ν, run (w.c (ν,0)) m = 1
  agree : ∀ᶠ ν in atTop, ∀ k < m, w.pair (ν,0) k = (u.a k ν,u.b k ν)
  count : ℕ
  key : Row → ℕ
  bound : ∀ i, key i < count
  rules : ∀ k < count, RuleAt w (fun i => key i = k) D

def Rewrites (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (b : ℕ) :=
  ∀ (m : ℕ) (q : Initial E m), Nonempty (Rewritten q (closedBall (0:E) b))

def RuleAt.toBox {w : Table PlaneGroup} {p : Row → Prop} {D : Set Plane}
    (r : RuleAt w p D) (B : PlaneBox) (e : B.small = arrays D) :
    B.packing.ByRule w w.next p where
  rule := r.rule
  s := r.s
  z := r.z
  ready := fun t => show station r.s (activeVars p r.z t) ∈ B.small from e.symm ▸ r.aux t
  old := r.old
  new := r.new
  outside := r.outside

theorem evolution {b : ℕ} (h : Rewrites Plane b)
    (B : PlaneBox) (e : B.small = arrays (closedBall (0:Plane) b))
    (l : Word PlaneScale.K) (hl : val l = 1) : Nonempty (B.Evolution l) := by
  obtain ⟨g,u,ha,hb⟩ := lift_row B.preserved l hl
  obtain ⟨r⟩ := h l.length u
  refine ⟨{
    w := r.w
    supportA := e.symm ▸ r.a
    supportB := e.symm ▸ r.b
    prefixes := e.symm ▸ r.prefixes
    g := g
    padA := fun ν j hj => congrArg Prod.fst (r.pad ν j hj)
    padB := fun ν j hj => congrArg Prod.snd (r.pad ν j hj)
    closes := r.closes
    a0 := fun k hk => Eq.trans (tail_eq.mpr ?_) (ha k hk)
    b0 := fun k hk => Eq.trans (tail_eq.mpr ?_) (hb k hk)
    count := r.count
    key := r.key
    bound := r.bound
    rules := fun k hk => (r.rules k hk).toBox B e
  }⟩
  · filter_upwards [r.agree] with i hi
    exact congrArg Prod.fst (hi k hk)
  · filter_upwards [r.agree] with i hi
    exact congrArg Prod.snd (hi k hk)

theorem degree_two (cover : PlaneScale.Covered) (W : PlaneScale.Splitting)
    {b : ℕ} (h : Rewrites Plane b)
    (x : groupHomology (Rep.trivial ℤ PlaneGroup ℤ) 2) : x = 0 := by
  obtain ⟨B,e⟩ := plane_box W b
  exact B.group_homology cover W (evolution h B e) x

end HaefligerThurston.Rapid
