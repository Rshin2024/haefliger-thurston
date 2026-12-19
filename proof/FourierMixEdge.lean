import FourierMixSafe
import BridgeLocalInput
/-!
# Elementary operations on coarse and fine torus edges

Representatives are the unique lifts in the common short chart.
Bounds for products and inverses are in the true action norm.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open scoped NNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k j K M : ℕ}
  {s : Schedule ι H n} {U : Set (Lifts ι)} {g h u v : Lifts ι}
  {a b c d : Actual ι} {f : Bool} {r : ℝ}

abbrev pick (a : Actual ι) := (torus ι).selected a

omit [DecidableEq ι] in
lemma pick_one (ι : Type) [Fintype ι] : pick (1:Actual ι) = 1 :=
  (torus ι).selected_eq (small_one ι) (map_one _)

structure Entry (s : Schedule ι H n) (U : Set (Lifts ι)) (k K : ℕ) (a : Actual ι) : Prop where
  projection : (torus ι).ρ (pick a) = a
  word : Word s U k K (pick a)

lemma Entry.mono (u : Entry s U k K a) (e : k≤j) (p : K≤M) : Entry s U j M a :=
  ⟨u.projection,u.word.mono e p⟩

lemma Entry.of_word (u : Word s U k K g) (w : Safe s U k K) (e : (torus ι).ρ g = a) :
    Entry s U k K a ∧ pick a = g := by
  have h := (torus ι).selected_eq (w.small u) e
  exact ⟨⟨by rw [pick,h,e],by rw [pick,h];exact u⟩,h⟩

lemma Entry.one (s : Schedule ι H n) (U : Set (Lifts ι)) (k K : ℕ) :
    Entry s U k K 1 := ⟨by rw [pick_one,map_one],by rw [pick_one];exact Word.one ..⟩

lemma Entry.mul (u : Entry s U k K a) (v : Entry s U k K b)
    (w : Safe s U j M) (e : k≤j) (p : 2*K≤M) :
    Entry s U j M (a*b) ∧ pick (a*b) = pick a * pick b :=
  of_word ((u.word.mul v.word).mono e (by omega)) w
    (by rw [map_mul,u.projection,v.projection])

lemma Entry.inv (u : Entry s U k K a) (signed : Signed U)
    (w : Safe s U j M) (e : k≤j) (p : K≤M) :
    Entry s U j M a⁻¹ ∧ pick a⁻¹ = (pick a)⁻¹ :=
  of_word ((u.word.inv signed).mono e p) w (by rw [map_inv,u.projection])

def rate (s : Schedule ι H n) (f : Bool) := if f then s.t^(n+2) else s.t

omit [DecidableEq ι] in
lemma rate_pos (s : Schedule ι H n) (f : Bool) : 0 < rate s f := by
  have h := s.pos
  unfold rate;split <;> positivity

omit [DecidableEq ι] in
lemma rate_le (s : Schedule ι H n) (f : Bool) : rate s f ≤ s.t := by
  unfold rate
  split
  · exact pow_le_of_le_one s.pos.le s.unit (by omega)
  · exact le_rfl

structure Edge (s : Schedule ι H n) (U : Set (Lifts ι)) (k K : ℕ) (f : Bool)
    (a b : Actual ι) : Prop where
  left : Entry s U k K a
  right : Entry s U k K b
  close : Near (rate s f*s.bound k) (action (pick a)) (action (pick b))

lemma Edge.symm (u : Edge s U k K f a b) : Edge s U k K f b a :=
  ⟨u.right,u.left,u.close.symm⟩

lemma Edge.mono (u : Edge s U k K f a b) (e : k≤j) (p : K≤M) : Edge s U j M f a b :=
  ⟨u.left.mono e p,u.right.mono e p,u.close.mono
    (mul_le_mul_of_nonneg_left (s.bound_mono e) (rate_pos _ _).le)⟩

lemma Edge.weak (u : Edge s U k K f a b) : Edge s U k K false a b :=
  ⟨u.left,u.right,u.close.mono (mul_le_mul_of_nonneg_right (rate_le _ _) (s.nn _))⟩

lemma Entry.self (u : Entry s U k K a) : Edge s U k K true a a := by
  refine ⟨u,u,fun _ => ?_⟩
  rw [sub_self,norm_zero];exact mul_nonneg (rate_pos _ _).le (s.nn _)

omit [DecidableEq ι] in
lemma action_lip (h : ∀ x, ‖fderiv ℝ (action g) x‖ ≤ 2) : Lip 2 (action g) := by
  have a : LipschitzWith (2:ℝ≥0) (action g) :=
    lipschitzWith_of_nnnorm_fderiv_le ((action_smooth _).differentiable (by simp)) h
  exact fun x y => a.norm_sub_le x y

omit [DecidableEq ι] in
lemma mul_close (p : torusGauge g 1 ≤ 1/2) (a : Near r (action g) (action h))
    (b : Near r (action u) (action v)) : Near (3*r) (action (g*u)) (action (h*v)) := by
  have c : Near (2*r) (action (g*u)) (action (g*v)) := fun x =>
    (action_lip (Cut.first p) _ _).trans (mul_le_mul_of_nonneg_left (b x) (by norm_num))
  have d : Near r (action (g*v)) (action (h*v)) := fun x => a _
  exact (c.trans d).mono (le_of_eq (by ring))

omit [DecidableEq ι] in
lemma inv_close (p : torusGauge g 1 ≤ 1/2) (a : Near r (action g) (action h)) :
    Near (2*r) (action g⁻¹) (action h⁻¹) := by
  intro x
  have e : action h (action h⁻¹ x) = x := by simpa using action_inv h⁻¹ x
  have d := a.symm (action h⁻¹ x)
  rw [e] at d
  have h := (action_lip (Cut.derivatives p) _ _).trans (mul_le_mul_of_nonneg_left d (by norm_num))
  rwa [action_inv] at h

lemma boost (s : Schedule ι H n) (k : ℕ) : 3*s.bound k ≤ s.bound (k+1) := by
  linarith [s.pairing_price k,s.nn k,pow_nonneg (s.nn k) (logExp ι n)]

lemma Edge.mul (u : Edge s U k K f a b) (v : Edge s U k K f c d)
    (w : Safe s U j M) (e : k+1≤j) (p : 2*K≤M) : Edge s U j M f (a*c) (b*d) := by
  obtain ⟨ac,hac⟩ := u.left.mul v.left w (by omega) p
  obtain ⟨bd,hbd⟩ := u.right.mul v.right w (by omega) p
  refine ⟨ac,bd,?_⟩
  rw [hac,hbd]
  have h := w _ (u.left.word.mono (by omega) (by omega))
  apply (mul_close (h.trans (by norm_num)) u.close v.close).mono
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((boost s k).trans (s.bound_mono e)) (rate_pos _ _).le

lemma Edge.inv (u : Edge s U k K f a b) (signed : Signed U)
    (w : Safe s U j M) (e : k+1≤j) (p : K≤M) : Edge s U j M f a⁻¹ b⁻¹ := by
  obtain ⟨ac,hac⟩ := u.left.inv signed w (by omega) p
  obtain ⟨bd,hbd⟩ := u.right.inv signed w (by omega) p
  refine ⟨ac,bd,?_⟩
  rw [hac,hbd]
  have h := w _ (u.left.word.mono (by omega) p)
  apply (inv_close (h.trans (by norm_num)) u.close).mono
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith [boost s k,s.nn k,s.bound_mono e]) (rate_pos _ _).le

end HaefligerThurston.Fourier.Tower.Mix
