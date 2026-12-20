import EvaluationPostBridge
/-!
# The original inputs and the unsmoothed evaluation in the concrete group
-/
noncomputable section
namespace HaefligerThurston.Post
open Smooth Width Evaluation Filter Rapid Hopf
variable {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℝ} {r : ℕ} {M : ℝ}

def inputMap (g : Evaluation.Input ι) : Diff (Space ι) :=
  ⟨g.perm, g.forward, g.backward, 1,fun x hx => g.inside x (by simpa using hx)⟩

def original (ι : Type) [Fintype ι] (b : Bool) : Family ι := fun p => inputMap (p.g b)

omit [DecidableEq ι] in
lemma original_inside (p : Batch ι) (b : Bool) : Inside ((original ι b p).val) 1 :=
  fun x hx => (p.g b).inside x (by simpa using hx)

lemma original_values (ι : Type) [Fintype ι] [DecidableEq ι] (b : Bool) :
    Values (original ι b) (points (translate 4 (pairField ι b))) :=
  fun p => funext fun x => (sample_recovers p.g p.u p.w b x).symm

lemma original_bound {p : Batch ι} (h : High (data p) 1 r 0 M) (hM : 0 ≤ M) (b : Bool) :
    gauge (original ι b p) r ≤ normCost ι r * (p.u.val^4*M) := by
  have hd : Difference (Rapid.act (original ι b p)) id r (p.u.val^4*M) := by
    intro i
    let f := (data p).v (b,i)
    refine ⟨K ι (p.u.val^4)*f,fun x => ?_,fun x => ?_⟩
    · change p.u.val^4 * ((p.u.val^4)⁻¹ *
        value x ((p.g b).shift i)) = _
      rw [mul_inv_cancel_left₀ (pow_pos p.u.property.1 4).ne']
      rfl
    · have he := (h (b,i) x).scale (p.u.val^4)
      rw [abs_of_pos (pow_pos p.u.property.1 4)] at he
      exact he
  exact gauge_le (hd.frechet (mul_nonneg (pow_nonneg p.u.property.1.le _) hM)
    (smooth_move _))

lemma original_decay (ι : Type) [Fintype ι] [DecidableEq ι] (b : Bool) :
    Decay 4 (original ι b) := by
  intro r
  refine ⟨_,Cheap.const (show 0 ≤ normCost ι r by unfold normCost;positivity),?_⟩
  filter_upwards [low_later ι r] with p hp
  simpa only [mul_one] using original_bound (M:=1) (r:=r) (p:=p) hp zero_le_one b

lemma original_paid (ι : Type) [Fintype ι] [DecidableEq ι] (b : Bool) :
    Paid (original ι b) := by
  refine ⟨0,fun r _ => normCost ι r,fun r => Cheap.const (by unfold normCost;positivity),?_⟩
  apply Eventually.of_forall
  intro p r M hM h
  rw [pow_zero,mul_one]
  apply (original_bound h (zero_le_one.trans hM) b).trans
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (zero_le_one.trans hM)
    (pow_le_one₀ p.u.property.1.le p.u.property.2)) (by unfold normCost;positivity)

omit [DecidableEq ι] in
def from_regular {J : Type} {U : Transform ι J} (h : Regular s U) (p : Data ι J) :
    Diff (Space ι) :=
  ⟨U p,(h p).1,(h p).2.1,1+s*p.β.val,fun x hx => (h p).2.2 x (by simpa using hx)⟩

namespace Letters
variable {L : Type} [LieRing L] [LieAlgebra ℚ L] {n : ℕ} {ts : Terms}
  (P : Alphabet ι (Two ι) L s n)

def raw (x : L) : Family ι :=
  fun p => from_regular (P.regular (existence ι) x) (data p)

lemma raw_inside (x : L) (p : Batch ι) :
    Inside (raw P x p).val (1+s*p.w.val) :=
  fun y hy => (P.regular (existence ι) x (data p)).2.2 y (by rw [dist_zero_right];exact hy)

lemma raw_values (x : L) : Values (raw P x) (actual (P.render (existence ι) x)) :=
  fun _ => rfl

lemma word_values (w : FreeGroup L) :
    Values (FreeGroup.lift (raw P) w) (actual (P.word (existence ι) w)) := by
  intro p
  have he : (FreeGroup.lift (raw P) w p).val = P.word (existence ι) w (data p) := by
    unfold Alphabet.word
    induction w using FreeGroup.induction_on with
    | C1 => rw [map_one,map_one];rfl
    | of x => rw [FreeGroup.lift_apply_of,FreeGroup.lift_apply_of];rfl
    | inv_of x h =>
      rw [map_inv,map_inv,Pi.inv_apply,Subgroup.coe_inv,Pi.inv_apply,h]
    | mul u v h k =>
      rw [map_mul,map_mul,Pi.mul_apply,Subgroup.coe_mul,Pi.mul_apply,h,k]
  exact congrArg (fun a : Equiv.Perm (Space ι) => ⇑a) he

lemma raw_error (hn : 1 ≤ n) (hb : BCH n ts) (ha : AssociativeOn ts L) (x : L) :
    Error 1 (actual (P.render (existence ι) x)) (fixed ι (Two ι)) := by
  have e := P.high (existence ι) hn hb ha (FreeGroup.of x)
  rw [Alphabet.word,FreeGroup.lift_apply_of] at e
  exact ⟨e,(P.regular _ x).support P.upper,fixed_support _ _⟩

lemma raw_decay (hn : 1 ≤ n) (hb : BCH n ts) (ha : AssociativeOn ts L) (x : L) :
    Decay 1 (raw P x) := raw_low (raw_error P hn hb ha x) (raw_values P x)

lemma raw_lost (hn : 1 ≤ n) (hb : BCH n ts) (ha : AssociativeOn ts L) (x : L) :
    Lost (raw P x) := lost_of_error (raw_error P hn hb ha x) (raw_values P x)

end Letters
end HaefligerThurston.Post
