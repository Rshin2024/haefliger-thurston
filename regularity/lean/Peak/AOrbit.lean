import Peak.AOrbitDefs
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Left translation on classes of equal increments

The power sum on the quotient only uses the energy estimate on finite
families of inequivalent representatives. No countability of the actor
group or of its quotient is needed.
-/

noncomputable section
namespace Peak.A

variable {d : Shape} (α : Alpha d)

private theorem inc_mul (g h a : El d) (i : Fin d.p) :
    inc α (g*h) a i = inc α g (h*a) i + inc α h a i := by
  unfold inc
  rw [mul_assoc]
  ring

private theorem same_translate (g : El d) {a b : El d} (h : Same α a b) :
    Same α (g*a) (g*b) := by
  intro k i
  have e := h (k*g) i
  rw [inc_mul, inc_mul, h g i] at e
  exact add_right_cancel e

private def classes : Setoid (El d) where
  r := Same α
  iseqv := ⟨fun _ _ _ => rfl, fun h g i => (h g i).symm,
    fun h k g i => (h g i).trans (k g i)⟩

private abbrev Points := Quotient (classes α)

private def translate (g : El d) : Points α → Points α :=
  Quotient.map (fun a => g*a) (fun _ _ h => same_translate α g h)

private theorem translate_one (a : Points α) : translate α 1 a = a := by
  induction a using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk (classes α)) (one_mul x)

private theorem translate_mul (g h : El d) (a : Points α) :
    translate α (g*h) a = translate α g (translate α h a) := by
  induction a using Quotient.inductionOn with
  | _ x => exact congrArg (Quotient.mk (classes α)) (mul_assoc g h x)

private def action (g : El d) : Equiv.Perm (Points α) where
  toFun := translate α g
  invFun := translate α g⁻¹
  left_inv a := by rw [← translate_mul, inv_mul_cancel, translate_one]
  right_inv a := by rw [← translate_mul, mul_inv_cancel, translate_one]

private def coordinate (g : El d) : Points α → Fin d.p → ℝ :=
  Quotient.lift (inc α g) (fun _ _ h => funext (h g))

private theorem coordinate_mk (g a : El d) :
    coordinate α g (Quotient.mk (classes α) a) = inc α g a := rfl

private theorem coordinate_rule (g h : El d) (a : Points α) (i : Fin d.p) :
    coordinate α (g*h) a i =
      coordinate α g (action α h a) i + coordinate α h a i := by
  induction a using Quotient.inductionOn with
  | _ x => exact inc_mul α g h x i

variable {α} {F : Fin d.p → El d} {H : Finset (El d)} {K : El d → ℝ} {B : ℝ}

private theorem coordinate_sum (h : Laws F H K B Set.univ α)
    (g : El d) (hg : g ∈ H) (i : Fin d.p) :
    Summable (fun a => |coordinate α g a i| ^ d.p) := by
  classical
  apply summable_of_sum_le (c := B) (fun a => pow_nonneg (abs_nonneg _) _)
  intro s
  let rep : Points α → El d := Quotient.out
  have pair : Set.Pairwise (↑(s.image rep) : Set (El d))
      (fun a b => ¬ Same α a b) := by
    intro a ha b hb hab e
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp hb
    have huv : Quotient.mk (classes α) u.out = Quotient.mk (classes α) v.out :=
      Quotient.sound e
    rw [Quotient.out_eq, Quotient.out_eq] at huv
    exact hab (congrArg rep huv)
  have bound := h.energy g hg i (s.image rep) (Set.subset_univ _) pair
  rw [Finset.sum_image (show Function.Injective rep from Quotient.out_injective).injOn] at bound
  simpa only [rep, ← coordinate_mk, Quotient.out_eq] using bound

/-- Realize a global finite-test law on its quotient of increment profiles. -/
theorem orbit_exists {d : Shape} {F : Fin d.p → El d} {H : Finset (El d)}
    {K : El d → ℝ} {B : ℝ} {α : Alpha d}
    (h : Laws F H K B Set.univ α) : Nonempty (Orbit F H) := by
  refine ⟨⟨Points α, Quotient.mk (classes α) 1, action α,
    translate_one α, translate_mul α, coordinate α, coordinate_rule α,
    coordinate_sum h, ?_, ?_⟩⟩
  · intro g hg a i
    induction a using Quotient.inductionOn with
    | _ x => exact h.zero g hg x (Set.mem_univ _) i
  · intro j a i
    by_cases ha : a = Quotient.mk (classes α) 1
    · subst a
      simpa only [coordinate_mk, and_true] using h.hit j i
    induction a using Quotient.inductionOn with
    | _ x =>
      obtain e | e := h.support x (Set.mem_univ _)
      · exact (ha (Quotient.sound e)).elim
      · rw [coordinate_mk, e, ite_eq_right (fun h' => ha h'.2)]

end Peak.A
