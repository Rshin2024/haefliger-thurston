import Orbit.VMassRebase
import Orbit.VMassMeas
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! Mass transport on a countable measured action with tied arrows.
The choice of representatives is made at the source of each arrow. -/

noncomputable section
namespace HTOrbit.V.Space
open MeasureTheory
open scoped ENNReal

variable {G : Type} [Group G] [Countable G] (s : Space G)

omit [Countable G] in
private theorem tie_reverse (x : s.X) {a b : G} (h : s.tie x a b) :
    s.tie (s.T a x) a⁻¹ b⁻¹ := by
  rw [s.tie_shift, inv_mul_cancel]
  have he := (s.tie_left x b⁻¹ b a).mpr ((s.tie_equiv x).symm h)
  rwa [inv_mul_cancel] at he

private theorem selected_val {x : s.X} {a : G} (h : s.first x a) :
    (s.rep x a).val = a :=
  congrArg Subtype.val (s.rep_val x ⟨a,h⟩)

/-- At the fixed target, the inverses of arrows chosen at their own sources
index all the classes, with no assumption that the action is free. -/
private theorem reverse_bijective (x : s.X) :
    Function.Bijective (fun a : {g : G // s.first (s.T g⁻¹ x) g} => s.rep x a.val⁻¹) := by
  constructor
  · intro a b h
    have ht := (s.rep_eq x a.val⁻¹ b.val⁻¹).mp h
    have hr := s.tie_reverse x ht
    rw [inv_inv, inv_inv] at hr
    have hb : s.first (s.T a.val⁻¹ x) b.val := by
      rw [s.tie_T ht]
      exact b.property
    apply Subtype.ext
    have he := congrArg Subtype.val ((s.rep_eq _ _ _).mpr hr)
    rwa [s.selected_val a.property, s.selected_val hb] at he
  · intro b
    let a := s.rep (s.T b.val x) b.val⁻¹
    have ht : s.tie (s.T b.val x) b.val⁻¹ a.val :=
      (s.tie_equiv _).symm (s.rep_tie _ _)
    have hr := s.tie_reverse _ ht
    rw [← s.T_mul, inv_mul_cancel, s.T_one, inv_inv] at hr
    have ha : s.first (s.T a.val⁻¹ x) a.val := by
      rw [← s.tie_T hr]
      exact a.property
    exact ⟨⟨a.val,ha⟩, ((s.rep_eq _ _ _).mpr ((s.tie_equiv x).symm hr)).trans
      (s.rep_val x b)⟩

private theorem reverse_tsum (x : s.X) (v : s.O x → ℝ≥0∞) :
    (∑' g : G, {a | s.first (s.T a⁻¹ x) a}.indicator (fun a => v (s.rep x a⁻¹)) g) =
      ∑' a, v a := by
  rw [← tsum_subtype]
  exact (Equiv.ofBijective _ (s.reverse_bijective x)).tsum_eq v

theorem reb_T (x : s.X) (h : G) (a : s.O x) :
    s.T (s.reb x h a).val (s.T h x) = s.T a.val x := by
  change s.T (s.rep (s.T h x) (a.val * h⁻¹)).val (s.T h x) = _
  rw [s.tie_T (s.rep_tie _ _), ← s.T_mul, inv_mul_cancel_right]

/-- The integral of a nonnegative compatible row sum equals that of the
corresponding column sum. Parallel distinct classes at a point are retained. -/
theorem mass (f : ∀ x, s.O x → s.O x → ℝ≥0∞)
    (hm : ∀ a b : G, Measurable (fun x => f x (s.rep x a) (s.rep x b)))
    (hc : ∀ x h a b, f (s.T h x) (s.reb x h a) (s.reb x h b) = f x a b) :
    (∫⁻ x, ∑' a, f x (s.o x) a ∂s.μ) = ∫⁻ x, ∑' a, f x a (s.o x) ∂s.μ := by
  classical
  let P (g : G) : s.X → ℝ≥0∞ :=
    {x | s.first x g}.indicator (fun x => f x (s.o x) (s.rep x g))
  have hP (g : G) : Measurable (P g) := (hm 1 g).indicator (s.first_meas g)
  calc
    _ = ∫⁻ x, ∑' g : G, P g x ∂s.μ :=
      lintegral_congr (s.tsum_first (fun x a => f x (s.o x) a))
    _ = ∑' g : G, ∫⁻ x, P g x ∂s.μ :=
      lintegral_tsum fun g => (hP g).aemeasurable
    _ = ∑' g : G, ∫⁻ x, P g (s.T g⁻¹ x) ∂s.μ :=
      tsum_congr fun g => ((s.preserve g⁻¹).lintegral_comp (hP g)).symm
    _ = ∫⁻ x, ∑' g : G, P g (s.T g⁻¹ x) ∂s.μ :=
      (lintegral_tsum (f := fun g x => P g (s.T g⁻¹ x))
        fun g => ((hP g).comp (s.preserve g⁻¹).measurable).aemeasurable).symm
    _ = _ := by
      apply lintegral_congr
      intro x
      refine Eq.trans ?_ (s.reverse_tsum x (fun a => f x a (s.o x)))
      apply tsum_congr
      intro g
      have he := hc x g⁻¹ (s.rep x g⁻¹) (s.o x)
      rw [s.reb_self, s.reb_o, inv_inv] at he
      simp only [P, Set.indicator, Set.mem_ofPred_eq, he]

end HTOrbit.V.Space
