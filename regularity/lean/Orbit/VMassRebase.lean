import Orbit.VIndex

/-! Reindexing a fiber at a new anchor preserves its classes, including parallel arrows. -/

noncomputable section
namespace HTOrbit.V.Space
variable {G : Type} [Group G] [Countable G] (s : Space G)

/-- Changing the anchor to `T h x` acts on the right by `h⁻¹`. -/
def reb (x : s.X) (h : G) : s.O x ≃ s.O (s.T h x) where
  toFun a := s.rep (s.T h x) (a.val * h⁻¹)
  invFun b := s.rep x (b.val * h)
  left_inv a := by
    refine Eq.trans ?_ (s.rep_val x a)
    apply (s.rep_eq x _ _).mpr
    have e := (s.tie_shift x h _ _).mp (s.rep_tie (s.T h x) (a.val * h⁻¹))
    rw [inv_mul_cancel_right] at e
    exact e
  right_inv b := by
    refine Eq.trans ?_ (s.rep_val (s.T h x) b)
    apply (s.rep_eq _ _ _).mpr
    rw [s.tie_shift, inv_mul_cancel_right]
    exact s.rep_tie x (b.val * h)

theorem reb_rep (x : s.X) (h a : G) :
    s.reb x h (s.rep x a) = s.rep (s.T h x) (a * h⁻¹) := by
  change s.rep (s.T h x) ((s.rep x a).val * h⁻¹) = _
  rw [s.rep_eq, s.tie_shift, inv_mul_cancel_right, inv_mul_cancel_right]
  exact s.rep_tie x a

theorem reb_o (x : s.X) (h : G) :
    s.reb x h (s.o x) = s.rep (s.T h x) h⁻¹ := by
  rw [o, s.reb_rep, one_mul]

theorem reb_self (x : s.X) (h : G) :
    s.reb x h (s.rep x h) = s.o (s.T h x) := by
  rw [s.reb_rep, mul_inv_cancel, o]

theorem reb_rho (x : s.X) (h g : G) (a : s.O x) :
    s.reb x h (s.ρ x g a) = s.ρ (s.T h x) g (s.reb x h a) := by
  change s.reb x h (s.rep x (g * a.val)) =
    s.rep (s.T h x) (g * (s.rep (s.T h x) (a.val * h⁻¹)).val)
  rw [s.reb_rep, s.rep_mul, mul_assoc]

end HTOrbit.V.Space
