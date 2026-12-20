import Uniform.Finite
import Uniform.Smooth
import Uniform.Forget

/-!
# The regularities that satisfy Haefliger–Thurston in every codimension

Here ℕ∞ is the type of extended natural numbers. Its top element denotes
smooth differentiability. In each finite order d+1 with d>0, there are
sphere classes which cannot be represented by forgetting smoothness
even up to free homotopy. They extend after passing to order one.
-/

noncomputable section
namespace RegularityProfile
open Cardinal
open scoped Topology TensorProduct

theorem classification (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ n : ℕ, 0 < n → ∀ x : Fiber r hr n,
      ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x)) ↔ r = 1 ∨ r = ⊤ :=
  compare_orders ConnectedInRange smooth_result finite_result r hr

theorem sphere_classification (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ n : ℕ, 0 < n → ∀ i : ℕ, i ≤ 2*n →
      ∀ f : C(↥(Metric.sphere (0 : E (i+1)) 1),Fiber r hr n),
        ∃ g : C(↥(Metric.closedBall (0 : E (i+1)) 1),Fiber r hr n),
          ∀ z : ↥(Metric.sphere (0 : E (i+1)) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z) ↔ r = 1 ∨ r = ⊤ :=
  compare_orders SphereProperty smooth_extensions finite_extensions r hr

theorem one_fill (n : ℕ) (hn : 0 < n) (k : ℕ) : Fill (Fiber 1 le_rfl n) k :=
  carry_fill (atFiniteFiber 0 n) (fun i _ => FiniteOrders.first_extension n hn i)

theorem no_smoothing (d : ℕ) (hd : 0 < d) :
    ∃ f : (ℕ → Bool) → C(Sphere (2*d+2),@Framed (finite d) (2*d)),
      (∀ a b, a ≠ b → ¬(f a).Homotopic (f b)) ∧
      ∀ a, ¬Bounds (f a) ∧
        (∀ g : C(Sphere (2*d+2),Fiber ⊤ le_top (2*d)),
          ¬(f a).Homotopic ((forget (hr:=(finite d).pos) (hs:=le_top) le_top (2*d)).comp g)) ∧
        Bounds ((forget (hr:=le_rfl) (hs:=(finite d).pos) (finite d).pos (2*d)).comp (f a)) := by
  obtain ⟨f,distinct,big⟩ := finite_family d hd
  have hn : 0 < 2*d := by omega
  refine ⟨f,distinct,fun a => ⟨big a,?_,?_⟩⟩
  · intro g h
    have h₁ : Bounds g := smooth_fill (2*d) hn (2*d+2) (by omega) g
    exact big a ((h₁.post _).homotopic h)
  · exact one_fill (2*d) hn (2*d+2) (2*d+2) le_rfl _

#print axioms classification
#print axioms sphere_classification
#print axioms one_fill
#print axioms no_smoothing
#print axioms smooth_result
#print axioms at_one
#print axioms first_failure
#print axioms rank_at_finite
#print axioms forget_basepoint
#print axioms forget_comp
#print axioms forget_nonconstant

end RegularityProfile
