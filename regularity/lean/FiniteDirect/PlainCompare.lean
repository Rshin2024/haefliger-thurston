import FiniteDirect.PlainCompareRealize
import FiniteCritical.LoopShift

/-!
# Comparing connectivity at every point

The homeomorphisms of the actual derivative path fibers carry cubical
loops to cubical loops, including in degree zero. The equivalences below
do not require any connectivity theorem.
-/

noncomputable section
namespace PlainFiniteHaefliger
open FiniteOrderTools
open scoped Topology unitInterval

section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

def loops (e : X ≃ₜ Y) (x : X) (i : ℕ) :
    GenLoop (Fin i) X x ≃ₜ GenLoop (Fin i) Y (e x) := by
  refine ((Homeomorph.refl (Fin i → I)).arrowCongr e).subtype ?_
  intro t
  change (∀ u ∈ Cube.boundary (Fin i), t u = x) ↔
    (∀ u ∈ Cube.boundary (Fin i), e (t u) = e x)
  simp only [e.injective.eq_iff]

def onHomotopy (e : X ≃ₜ Y) (x : X) (i : ℕ) :
    HomotopyGroup.Pi i X x ≃ HomotopyGroup.Pi i Y (e x) := by
  let u := loops e x i
  refine Quotient.congr u.toEquiv ?_
  intro a b
  change GenLoop.Homotopic a b ↔ GenLoop.Homotopic (u a) (u b)
  rw [LoopComparison.joined,LoopComparison.joined]
  refine ⟨fun h => h.map u.continuous,fun h => ?_⟩
  simpa only [u.symm_apply_apply] using h.map u.symm.continuous

end

section Order
variable [FiniteDirect.Regularity]

/-- The cubical homotopy sets correspond at every point of the fiber. -/
def homotopyEquivAt (n : ℕ) (y : Framed n) (i : ℕ) :
    HomotopyGroup.Pi i (Framed n) y ≃
      HomotopyGroup.Pi i (FiniteGerms.Framed n) (fiberHomeo n y) :=
  onHomotopy (fiberHomeo n) y i

/-- At the distinguished basepoint the path is constant in both presentations. -/
def homotopyEquiv (n i : ℕ) :
    HomotopyGroup.Pi i (Framed n) (basepoint n) ≃
      HomotopyGroup.Pi i (FiniteGerms.Framed n) (FiniteGerms.basepoint n) := by
  rw [← fiber_basepoint]
  exact homotopyEquivAt n (basepoint n) i

theorem questionAt_iff (n : ℕ) : QuestionAt n ↔
    ∀ y : FiniteGerms.Framed n, ∀ i : ℕ, i ≤ n + 1 →
      Subsingleton (HomotopyGroup.Pi i (FiniteGerms.Framed n) y) := by
  constructor
  · intro h y i hi
    obtain ⟨z, rfl⟩ := (fiberHomeo n).surjective y
    let _ := h z i hi
    exact (homotopyEquivAt n z i).symm.injective.subsingleton
  · intro h z i hi
    let _ := h (fiberHomeo n z) i hi
    exact (homotopyEquivAt n z i).injective.subsingleton

/-- Exact equivalence with the all-basepoint statement at the chosen order. -/
theorem question_iff : Question ↔
    ∀ n : ℕ, 0 < n → ∀ y : FiniteGerms.Framed n, ∀ i : ℕ, i ≤ n + 1 →
      Subsingleton (HomotopyGroup.Pi i (FiniteGerms.Framed n) y) :=
  ⟨fun h n hn => (questionAt_iff n).mp (h n hn),
    fun h n hn => (questionAt_iff n).mpr (h n hn)⟩

end Order

/-- The order is quantified explicitly outside the two classifying spaces. -/
theorem allOrders_iff : AllOrders ↔
    ∀ s : FiniteDirect.Regularity, ∀ n : ℕ, 0 < n →
      ∀ y : @FiniteGerms.Framed s n, ∀ i : ℕ, i ≤ n + 1 →
        Subsingleton (HomotopyGroup.Pi i (@FiniteGerms.Framed s n) y) :=
  ⟨fun h s => (@question_iff s).mp (h s),
    fun h s => (@question_iff s).mpr (h s)⟩

/-- Every positive natural number is represented by a regularity record. -/
theorem represented_order (r : ℕ) (hr : 0 < r) :
    @FiniteDirect.order ⟨r - 1⟩ = r := Nat.sub_add_cancel hr

/-- An equivalent statement indexed directly by positive integers. -/
theorem allOrders_iff_positive : AllOrders ↔
    ∀ r : ℕ, 0 < r → ∀ n : ℕ, 0 < n → ∀ y : @FiniteGerms.Framed ⟨r-1⟩ n,
      ∀ i : ℕ, i ≤ n + 1 →
        Subsingleton (HomotopyGroup.Pi i (@FiniteGerms.Framed ⟨r-1⟩ n) y) := by
  rw [allOrders_iff]
  constructor
  · exact fun h r _ => h ⟨r-1⟩
  · rintro h ⟨k⟩
    exact h (k+1) (Nat.succ_pos k)

/-- Codimension one, derivative order two, and degrees zero through two. -/
theorem criticalLine_iff : CriticalLine ↔
    ∀ y : @FiniteGerms.Framed ⟨1⟩ 1, ∀ i : ℕ, i ≤ 2 →
      Subsingleton (HomotopyGroup.Pi i (@FiniteGerms.Framed ⟨1⟩ 1) y) :=
  @questionAt_iff ⟨1⟩ 1

/-- Specialization at order two requires only the general statement at that order. -/
theorem criticalLine_of_order_two (h : @Question ⟨1⟩) : CriticalLine :=
  h 1 (by decide)

theorem criticalLine_of_all (h : AllOrders) : CriticalLine :=
  criticalLine_of_order_two (h ⟨1⟩)

end PlainFiniteHaefliger
