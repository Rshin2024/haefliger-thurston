import AffinePlotEdge
import FactorRealTransport
import NearbyLaw

/-!
# Local triviality of the affine edge class

Any additive local function to an abelian group induces an additive
function on the group of rapid germs. Its vanishing there, by the
actual bounded commutator splitting, implies uniform vanishing on
a small neighborhood in each fixed support ball.
-/

noncomputable section
namespace HaefligerThurston.AffinePlot
open Rapid Local Filter Summation

theorem local_trivial {G A : Type} [Group G] [AddCommGroup A]
    (D : Scale G) (W : D.Splitting) (f : G → A)
    (add : ∀ b, ∃ m, ∀ x ∈ D.U b m, ∀ y ∈ D.U b m, f (x*y) = f x + f y)
    (b : ℕ) : ∃ m, ∀ x ∈ D.U b m, f x = 0 := by
  let F : D.K → Tail A := fun x => Germ.map f x.val
  have hF (x y : D.K) : F (x*y) = F x + F y := by
    obtain ⟨u,hu,rfl⟩ := D.out x
    obtain ⟨v,hv,rfl⟩ := D.out y
    exact tail_eq.mpr (D.two add u v hu hv)
  have h₀ : F 1 = 0 := by
    have e := hF 1 1
    rw [mul_one] at e
    exact add_left_cancel (show F 1 + F 1 = F 1 + 0 by rw [← e,add_zero])
  have hc : D.Chart (fun _ _ => (0:ℤ)) :=
    ⟨fun _ => rfl,fun _ => rfl,fun _ => ⟨0,fun _ _ _ _ _ _ => rfl⟩⟩
  have hzero (x : D.K) : F x = 0 := by
    obtain ⟨w,hw⟩ := W.perfect hc x
    have h₁ := primitive_word (c:=fun _ _ => 0) h₀ (fun a d => by rw [hF,add_zero]) w
    have h₂ := primitive_word (c:=fun _ _ => 0) (f:=fun _ : D.K => (0:Tail A)) rfl
      (fun _ _ => by rw [add_zero,add_zero]) w
    rw [← hw,h₁,← h₂]
  obtain ⟨m,hm⟩ := D.uniform (P := fun x _ => f x = 0)
    (fun u _ hu _ => tail_eq.mp (hzero ⟨tail u,hu⟩)) b
  exact ⟨m,fun x hx => hm x hx x hx⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma class₁_small (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (b : ℕ) :
    ∃ m, ∀ x ∈ (scale E).U b m, class₁ x = 0 := by
  apply local_trivial _ (Factor.Concrete.splitting E).some
  intro r
  obtain ⟨m,h⟩ := Nearby.small_uniform (E:=E) (by norm_num : (0:ℝ) < 1/100) r
  exact ⟨m,fun _ hx _ hy => class₁_mul (h _ hx) (h _ hy)⟩

end HaefligerThurston.AffinePlot
