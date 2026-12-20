import FiniteDirect.Order
import FiniteDirect.ClosedFree
import FiniteDirect.SmoothConjecture

/-! Free nullhomotopies on simplex boundaries imply vanishing of based
homotopy groups, including path components tested by a two-point sphere. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.Fast
open Hur
open scoped Topology unitInterval

variable {X : Type} [TopologicalSpace X]

omit [FiniteDirect.Regularity] in
lemma joined_of_zero (h : ∀ f : C(SphereGlue.Edge 0,X),
    ∃ y, f.Homotopic (ContinuousMap.const _ y)) (a b : X) : Joined a b := by
  let g : Fin (0+2) → C(S 0,X) := fun j => ContinuousMap.const _ (if j = 0 then a else b)
  have hg (j) : Based a (g j) := fun z hz => (rim_empty z hz).elim
  let t : S 0 := stdSimplex.vertex 0
  obtain ⟨y,⟨H⟩⟩ := h (SphereGlue.glue hg)
  have hu (j : Fin (0+2)) : Joined (g j t) y := by
    rw [← SphereGlue.eval hg]
    exact ⟨H.evalAt _⟩
  have ha : Joined a y := by simpa [g] using hu 0
  have hb : Joined b y := by simpa [g] using hu 1
  exact ha.trans hb.symm

omit [FiniteDirect.Regularity] in
theorem initial_at (n : ℕ) (hn : 0 < n) (x : X)
    (h : ∀ i : ℕ, i < n → ∀ f : C(SphereGlue.Edge i,X),
      ∃ y, f.Homotopic (ContinuousMap.const _ y)) :
    ∀ i : ℕ, i < n → Subsingleton (π_ i X x) := by
  let _ : PathConnectedSpace X := ⟨⟨x⟩, joined_of_zero (h 0 hn)⟩
  intro i hi
  rcases Nat.eq_zero_or_pos i with e|hp
  · subst i
    exact HomotopyGroup.pi0EquivZerothHomotopy.injective.subsingleton
  apply Closed.low hp
  intro f
  obtain ⟨y,hf⟩ := h i hi f
  let p := PathConnectedSpace.somePath x y
  have hxy : (ContinuousMap.const (SphereGlue.Edge i) x).Homotopic (ContinuousMap.const _ y) := by
    exact ⟨{ toFun := fun z => p z.1
             continuous_toFun := p.continuous.comp continuous_fst
             map_zero_left := fun _ => p.source
             map_one_left := fun _ => p.target }⟩
  obtain ⟨H⟩ := hxy.trans hf.symm
  exact ⟨H.toContinuousMap, H.apply_zero, H.apply_one⟩

theorem initial (h : ∀ n : ℕ, ∀ i : ℕ, i < n → ∀ f : C(SphereGlue.Edge i,Framed n),
    ∃ y, f.Homotopic (ContinuousMap.const _ y)) : InitialConnectivity :=
  fun n hn => initial_at n hn (basepoint n) (h n)

end FiniteOrderTools.FiniteGerms.Fast
