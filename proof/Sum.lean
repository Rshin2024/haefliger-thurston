import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Group

/-!
# Algebra in the summation argument

Products are ordered. No topology is imposed on the extension or the kernel.
-/

open scoped commutatorElement
namespace HaefligerThurston.Summation
noncomputable section

variable {G E H : Type} [Group G] [Group E] [Group H]

/-- Ordered product with factors numbered 0 through n−1. -/
def run (f : ℕ → G) : ℕ → G
  | 0 => 1
  | n+1 => run f n * f n

@[simp] lemma run_zero (f : ℕ → G) : run f 0 = 1 := rfl
lemma run_succ (f : ℕ → G) (n : ℕ) : run f (n+1) = run f n * f n := rfl

lemma run_congr {f g : ℕ → G} {n : ℕ} (h : ∀ i < n, f i = g i) :
    run f n = run g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [run_succ, run_succ, h n (Nat.lt_succ_self n), ih (fun i e => h i (Nat.lt_succ_of_lt e))]

lemma map_run (φ : G →* H) (f : ℕ → G) (n : ℕ) :
    φ (run f n) = run (fun i => φ (f i)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [run_succ, map_mul, ih, run_succ]

lemma run_cons (f : ℕ → G) (n : ℕ) :
    run f (n+1) = f 0 * run (fun i => f (i+1)) n := by
  induction n with
  | zero => simp [run_succ]
  | succ n ih => rw [run_succ, ih, run_succ (fun i => _), mul_assoc]

abbrev Word (G : Type) := List (G × G)

def val : Word G → G
  | [] => 1
  | x :: xs => ⁅x.1, x.2⁆ * val xs

@[simp] lemma val_append (a b : Word G) : val (a ++ b) = val a * val b := by
  induction a with
  | nil => simp [val]
  | cons a as ih => simp [val, ih, mul_assoc]

def entry (w : Word G) (k : ℕ) : G × G := w[k]?.getD (1,1)

lemma val_run (w : Word G) :
    val w = run (fun k => ⁅(entry w k).1, (entry w k).2⁆) w.length := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons, run_cons, val, ih]
    rfl

def Perfect (G : Type) [Group G] : Prop := ∀ x : G, ∃ w : Word G, val w = x

/-- The only extension hypothesis is centrality of the kernel of an epimorphism. -/
structure Central (E G : Type) [Group E] [Group G] where
  p : E →* G
  onto : Function.Surjective p
  central : ∀ {x}, p x = 1 → ∀ y, Commute x y

namespace Central
variable (C : Central E G)

def lift (x : G) : E := Function.surjInv C.onto x

@[simp] lemma p_lift (x : G) : C.p (C.lift x) = x :=
  Function.surjInv_eq C.onto x

def Fixes (T : MulAut E) : Prop := ∀ x, C.p x = 1 → T x = x

lemma diff {x y : E} (h : C.p x = C.p y) : C.p (x⁻¹ * y) = 1 := by
  rw [map_mul, map_inv, h, inv_mul_cancel]

lemma same_left {a a' : E} (h : C.p a = C.p a') (b : E) :
    ⁅a,b⁆ = ⁅a',b⁆ := by
  have e := (C.central (C.diff h) b).eq
  rw [commutatorElement_def, commutatorElement_def]
  calc
    _ = a * (b * (a⁻¹ * a')) * a'⁻¹ * b⁻¹ := by group
    _ = _ := by rw [← e]; group

lemma same {a a' b b' : E} (h : C.p a = C.p a') (k : C.p b = C.p b') :
    ⁅a,b⁆ = ⁅a',b'⁆ := by
  rw [C.same_left h, ← commutatorElement_inv, C.same_left k, commutatorElement_inv]

/-- A commutator determined by the projections of its two arguments. -/
def bracket (a b : G) : E := ⁅C.lift a,C.lift b⁆

lemma bracket_eq {a b : G} {x y : E} (h : C.p x = a) (k : C.p y = b) :
    C.bracket a b = ⁅x,y⁆ :=
  C.same ((C.p_lift _).trans h.symm) ((C.p_lift _).trans k.symm)

@[simp] lemma p_bracket (a b : G) : C.p (C.bracket a b) = ⁅a,b⁆ := by
  simp [bracket]

@[simp] lemma bracket_one : C.bracket 1 1 = 1 := by simp [bracket]

def up (w : Word G) : Word E := w.map (fun x => (C.lift x.1, C.lift x.2))

@[simp] lemma p_up (w : Word G) : C.p (val (C.up w)) = val w := by
  induction w with
  | nil => simp [up,val]
  | cons x xs ih =>
    change C.p (⁅C.lift x.1,C.lift x.2⁆ * val (C.up xs)) = ⁅x.1,x.2⁆ * val xs
    rw [map_mul,map_commutatorElement,C.p_lift,C.p_lift, ih]

lemma word_lift (h : Perfect G) (g : G) : ∃ w : Word E, C.p (val w) = g := by
  obtain ⟨w,rfl⟩ := h g
  exact ⟨C.up w, C.p_up _⟩

lemma map_val_eq (T R : MulAut E) (h : ∀ x, C.p (T x) = C.p (R x)) (w : Word E) :
    T (val w) = R (val w) := by
  induction w with
  | nil => simp [val]
  | cons x xs ih =>
    rw [val, map_mul, map_mul, map_commutatorElement, map_commutatorElement,
      C.same (h x.1) (h x.2), ih]

theorem lift_unique (h : Perfect G) (T R : MulAut E)
    (hT : C.Fixes T) (hR : C.Fixes R) (hp : ∀ x, C.p (T x) = C.p (R x)) :
    T = R := by
  ext x
  obtain ⟨w,hw⟩ := C.word_lift h (C.p x)
  have hd := C.diff hw
  calc
    T x = T (val w * ((val w)⁻¹ * x)) := by rw [mul_inv_cancel_left]
    _ = R (val w * ((val w)⁻¹ * x)) := by
      rw [map_mul T, map_mul R, hT _ hd, hR _ hd, C.map_val_eq T R hp]
    _ = R x := by rw [mul_inv_cancel_left]

lemma commuting_lifts (h : Perfect G) (R T : MulAut E)
    (hR : C.Fixes R) (hT : C.Fixes T)
    (hp : ∀ x, C.p (R (T x)) = C.p (T (R x))) (x : E) : R (T x) = T (R x) := by
  have f {A B : MulAut E} (ha : C.Fixes A) (hb : C.Fixes B) : C.Fixes (A * B) := by
    intro y hy
    change A (B y) = y
    rw [hb _ hy, ha _ hy]
  exact DFunLike.congr_fun (C.lift_unique h _ _ (f hR hT) (f hT hR) hp) x

/-- It suffices to factor one projection as a word whose arguments
commute with the other projection. No lifting of commutation is assumed. -/
def FactorsAgainst (x y : G) : Prop :=
  ∃ w : Word G, val w = x ∧ ∀ z ∈ w, Commute z.1 y ∧ Commute z.2 y

lemma commute_bracket {a b y : E} (ha : Commute (C.p a) (C.p y))
    (hb : Commute (C.p b) (C.p y)) : Commute ⁅a,b⁆ y := by
  have h {t : E} (ht : Commute (C.p t) (C.p y)) : C.p (y*t*y⁻¹) = C.p t := by
    rw [map_mul,map_mul,map_inv,← ht.eq, mul_inv_cancel_right]
  have e := C.same (h ha) (h hb)
  rw [← conjugate_commutatorElement, mul_inv_eq_iff_eq_mul] at e
  exact e.symm

theorem commute_of_factors {x y : E} (h : FactorsAgainst (C.p x) (C.p y)) :
    Commute x y := by
  obtain ⟨w,hw,hs⟩ := h
  have hword : Commute (val (C.up w)) y := by
    clear hw
    induction w with
    | nil => exact Commute.one_left y
    | cons a as ih =>
      have h1 := hs a (List.mem_cons_self ..)
      have hc : Commute ⁅C.lift a.1,C.lift a.2⁆ y :=
        C.commute_bracket (by simpa using h1.1) (by simpa using h1.2)
      exact hc.mul_left (ih (fun b hb => hs b (List.mem_cons_of_mem a hb)))
  rw [← commutatorElement_eq_one_iff_commute,
    C.same_left (show C.p x = C.p (val (C.up w)) by rw [C.p_up,hw])]
  exact hword.commutator_eq

/-- The homomorphic section follows from vanishing of lifted relators.
Cancellation against a word over the inverse projection proves uniqueness. -/
theorem splits (h : Perfect G)
    (kill : ∀ w : Word E, C.p (val w) = 1 → val w = 1) :
    ∃ s : G →* E, Function.RightInverse s C.p := by
  choose w hw using C.word_lift h
  have uniq (a b : Word E) (hab : C.p (val a) = C.p (val b)) : val a = val b := by
    let v := w (C.p (val b))⁻¹
    apply mul_right_cancel (b := val v)
    rw [← val_append, ← val_append, kill (a ++ v), kill (b ++ v)]
    · rw [val_append, map_mul, show C.p (val v) = _ from hw _, mul_inv_cancel]
    · rw [val_append, map_mul, hab, show C.p (val v) = _ from hw _, mul_inv_cancel]
  refine ⟨⟨⟨fun x => val (w x), kill (w 1) (hw 1)⟩, ?_⟩, hw⟩
  intro x y
  change val (w (x*y)) = val (w x) * val (w y)
  rw [← val_append]
  apply uniq
  rw [hw,val_append,map_mul,hw,hw]

end Central
end
end HaefligerThurston.Summation
