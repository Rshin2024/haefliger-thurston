import FirstOrder.SphereTest
import FirstOrder.GGeometry
import FirstOrder.MJoint

/-!
# The two sides of the classification

Pass from the joint filling theorem in the order-one model to ordinary
homotopy groups and exact extensions. The geometric transfer works in
every degree. The negative half uses the previously checked family.
-/
noncomputable section
namespace FiniteOrders
open FiniteOrderTools
open scoped Topology HTFirst

def Joint : Prop := ∀ n : ℕ, 0 < n → ∀ N : ℕ,
  Strip.Acyclic (FiniteTransport.Box.transports n) N

theorem first_of_joint (J : Joint) (n : ℕ) (hn : 0 < n)
    (x : @PlainFiniteHaefliger.Framed ⟨0⟩ n) (i : ℕ) :
    Subsingleton (π_ i (@PlainFiniteHaefliger.Framed ⟨0⟩ n) x) :=
  HTFirst.Geometry.first_order n hn (J n hn) x i

theorem classification_of_joint (J : Joint) (r : ℕ) (hr : 0 < r) :
    AllCodim r ↔ r = 1 := by
  refine ⟨only_one r hr, ?_⟩
  rintro rfl n hn x i _
  exact first_of_joint J n hn x i

theorem weakly_contractible_iff_of_joint (J : Joint) (r : ℕ) (hr : 0 < r) :
    (∀ n : ℕ, 0 < n → ∀ x : @PlainFiniteHaefliger.Framed ⟨r-1⟩ n, ∀ j : ℕ,
      Subsingleton (π_ j (@PlainFiniteHaefliger.Framed ⟨r-1⟩ n) x)) ↔ r = 1 := by
  constructor
  · exact fun h => only_one r hr (fun n hn x i _ => h n hn x i)
  · rintro rfl
    exact first_of_joint J

theorem spheres_of_joint (J : Joint) (n : ℕ) (hn : 0 < n) (k : ℕ) : Extends 1 n k :=
  extensions_of_vanishing 1 n k hn (fun j _ x => first_of_joint J n hn x j)

end FiniteOrders
