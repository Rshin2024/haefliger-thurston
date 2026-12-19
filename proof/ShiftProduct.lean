import ShiftBounds
import ShiftCompression

/-!
# Two shifts with arbitrary passive Euclidean coordinates

The planar isotopies are evaluated at a time cut off in the remaining
variables. The resulting lifts commute on the entire product. Every
iterate and its inverse agree locally with a direct product on the
open tube of passive radius one.
-/

noncomputable section
namespace HaefligerThurston.Shifts.Product
open Set Metric Topology Filter
open HaefligerThurston.Rapid HaefligerThurston.Slots
open scoped ContDiff

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def passive : ContDiffBump (0:E) := ⟨1,2,by norm_num,by norm_num⟩
def time (t : ℝ) (z : E) := Real.smoothTransition t * passive E z

lemma time_smooth :
    ContDiff ℝ ∞ (fun q : ℝ × (Plane × E) => time E q.1 q.2.2) :=
  (Real.smoothTransition.contDiff.comp contDiff_fst).mul
    ((passive E).contDiff.comp (contDiff_snd.comp contDiff_snd))

lemma time_zero (t : ℝ) (z : E) (hz : 2 ≤ ‖z‖) : time E t z = 0 := by
  have he : passive E z = 0 := (passive E).zero_of_le_dist (by rw [dist_zero_right]; exact hz)
  rw [time,he,mul_zero]

lemma time_one (z : E) (hz : z ∈ ball (0:E) 1) : time E 1 z = 1 := by
  have he : passive E z = 1 := (passive E).one_of_mem_closedBall (ball_subset_closedBall hz)
  rw [time,he,Real.smoothTransition.one,one_mul]

section Lift
variable {g : Diff Plane} {p : ℝ → Diff Plane} (h : Isotopy g p 3)

def perm (p : ℝ → Diff Plane) (t : ℝ) : Equiv.Perm (Plane × E) where
  toFun x := (p (time E t x.2) • x.1,x.2)
  invFun x := ((p (time E t x.2))⁻¹ • x.1,x.2)
  left_inv := by intro x; dsimp only; rw [inv_smul_smul]
  right_inv := by intro x; dsimp only; rw [smul_inv_smul]

include h

lemma lift_forward : ContDiff ℝ ∞ (fun q : ℝ × (Plane × E) => perm E p q.1 q.2) :=
  (h.forward.comp ((time_smooth E).prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    (contDiff_snd.comp contDiff_snd)

lemma lift_backward : ContDiff ℝ ∞ (fun q : ℝ × (Plane × E) => (perm E p q.1).symm q.2) :=
  (h.inverse.comp ((time_smooth E).prodMk (contDiff_fst.comp contDiff_snd))).prodMk
    (contDiff_snd.comp contDiff_snd)

lemma lift_inside (t : ℝ) : Inside (perm E p t) 3 := by
  rintro ⟨x,z⟩ hx
  rw [Prod.norm_def] at hx
  change (p (time E t z) • x,z) = (x,z)
  rcases lt_max_iff.mp hx with hx|hz
  · exact Prod.ext (h.inside _ x hx) rfl
  · have hz' : 3 < ‖z‖ := hz
    rw [time_zero E t z (by linarith),h.start 0 le_rfl,one_smul]

def lift (t : ℝ) : Diff (Plane × E) :=
  ⟨perm E p t,(lift_forward E h).comp (contDiff_const.prodMk contDiff_id),
    (lift_backward E h).comp (contDiff_const.prodMk contDiff_id),3,lift_inside E h t⟩

lemma lift_smul (t : ℝ) (x : Plane × E) :
    lift E h t • x = (p (time E t x.2) • x.1,x.2) := rfl

lemma lift_isotopy : Isotopy (lift E h 1) (lift E h) 3 where
  start t ht := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=Plane × E)
    intro x
    rw [lift_smul,time,Real.smoothTransition.zero_of_nonpos ht,zero_mul,h.start 0 le_rfl,
      one_smul,one_smul]
  finish t ht := by
    apply FaithfulSMul.eq_of_smul_eq_smul (α:=Plane × E)
    intro x
    rw [lift_smul,lift_smul,time,time,Real.smoothTransition.one_of_one_le ht,
      Real.smoothTransition.one]
  inside := lift_inside E h
  forward := lift_forward E h
  inverse := lift_backward E h

lemma lift_pow (n : ℕ) {x : Plane × E} (hx : x.2 ∈ ball (0:E) 1) :
    (lift E h 1)^n • x = (g^n • x.1,x.2) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_smul,one_smul]
  | succ n ih =>
    rw [pow_succ',mul_smul,ih,lift_smul]
    dsimp only
    rw [time_one _ _ hx,h.finish _ le_rfl,pow_succ',mul_smul]

end Lift

def row := lift E R_isotopy 1
def col := lift E T_isotopy 1

lemma commute_path (s t : ℝ) :
    Commute (lift E R_isotopy s) (lift E T_isotopy t) := by
  apply FaithfulSMul.eq_of_smul_eq_smul (α:=Plane × E)
  intro x
  rw [mul_smul,mul_smul,lift_smul,lift_smul,lift_smul,lift_smul]
  dsimp only
  rw [← mul_smul,← mul_smul,(Shifts.commute_path _ _).eq]

lemma commute : Commute (row E) (col E) := commute_path E 1 1

def translated (i : Index) := (row E) ^ i.1 * (col E) ^ i.2
def target := rect ×ˢ ball (0:E) 1

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma target_open : IsOpen (target E) := rect_open.prod isOpen_ball
omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma target_nonempty : (target E).Nonempty :=
  rect_nonempty.prod ⟨0,mem_ball_self zero_lt_one⟩

omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
lemma target_inside {x : Plane × E} (hx : x ∈ target E) : x ∈ closedBall (0:Plane × E) 1 := by
  rw [mem_closedBall_zero_iff,Prod.norm_def]
  exact max_le (mem_closedBall_zero_iff.mp (active_closedBall (rect_active hx.1)))
    (mem_closedBall_zero_iff.mp (ball_subset_closedBall hx.2))

lemma translate_eq (i : Index) {x : Plane × E} (hx : x.2 ∈ ball (0:E) 1) :
    translated E i • x = (shift i • x.1,x.2) := by
  rw [translated,row,col,mul_smul,lift_pow _ T_isotopy _ hx,
    lift_pow _ R_isotopy _ (show (T^i.2 • x.1,x.2).2 ∈ ball (0:E) 1 from hx),shift,mul_smul]

lemma translate_inv (i : Index) {x : Plane × E} (hx : x.2 ∈ ball (0:E) 1) :
    (translated E i)⁻¹ • x = ((shift i)⁻¹ • x.1,x.2) := by
  apply MulAction.injective (translated E i)
  dsimp only
  rw [smul_inv_smul,translate_eq E i (show ((shift i)⁻¹ • x.1,x.2).2 ∈ ball (0:E) 1 from hx)]
  dsimp only
  rw [smul_inv_smul]

lemma translate_inside (i : Index) {x : Plane × E} (hx : x ∈ target E) :
    translated E i • x ∈ closedBall (0:Plane × E) 1 := by
  rw [translate_eq E i hx.2,mem_closedBall_zero_iff,Prod.norm_def]
  have h := rect_active hx.1
  exact max_le (mem_closedBall_zero_iff.mp (active_closedBall
    (by rw [shift_smul i h]; exact forward_active i h)))
    (mem_closedBall_zero_iff.mp (ball_subset_closedBall hx.2))

lemma translate_index {i j : Index} {x y : Plane × E} (hx : x ∈ target E) (hy : y ∈ target E)
    (he : translated E i • x = translated E j • y) : i = j := by
  rw [translate_eq E i hx.2,translate_eq E j hy.2] at he
  exact shift_index (rect_window hx.1) (rect_window hy.1) (congrArg Prod.fst he)

end HaefligerThurston.Shifts.Product
