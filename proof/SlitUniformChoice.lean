import SlitVertical
import Mathlib.Data.Nat.Pairing

/-!
# One selector detecting failure of a uniform radius

If each proposed radius has bad slots arbitrarily far out, choose a
strictly increasing sequence in the proper weight, visiting every
radius infinitely often. A single parameter choice then witnesses
the failure of all radii.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Uniform
open Filter Set Real

variable {I X : Type} [Nonempty X] {a : Weight I}

lemma increasing {u : ℕ → I} (h : ∀ n, a.val (u n) < a.val (u (n+1))) :
    Function.Injective u := by
  have he : StrictMono (a.val ∘ u) := strictMono_nat_of_lt_succ h
  exact Function.Injective.of_comp he.injective

theorem bad_selector (a : Weight I) (B : ℕ → I → X → Prop)
    (h : ∀ k, ∃ᶠ i in cofinite, ∃ x, B k i x) :
    ∃ t : I → X, ∀ k, ∃ᶠ i in cofinite, B k i (t i) := by
  classical
  have q (n : ℕ) (r : ℝ) : ∃ i, r < a.val i ∧ ∃ x, B (Nat.unpair n).1 i x := by
    obtain ⟨i,hi,hj⟩ := ((h (Nat.unpair n).1).and_eventually
      (a.proper.diverge.eventually (eventually_gt_atTop r))).exists
    exact ⟨i,hj,hi⟩
  choose f hf hg using q
  let u : ℕ → I := Nat.rec (f 0 0) (fun n i => f (n+1) (a.val i))
  have e (n) : u (n+1) = f (n+1) (a.val (u n)) := rfl
  have hu : Function.Injective u := increasing (a:=a) (fun n => hf _ _)
  have he (n : ℕ) : ∃ x, B (Nat.unpair n).1 (u n) x := by
    cases n with
    | zero => exact hg 0 0
    | succ n => rw [e];exact hg _ _
  choose x hx using he
  let t : I → X := Function.extend u x (fun _ => Classical.arbitrary X)
  have ht (n) : t (u n) = x n := hu.extend_apply _ _ _
  refine ⟨t,?_⟩
  intro k
  by_contra hn
  have ha := not_frequently.mp hn
  let v : ℕ → I := fun n => u (Nat.pair k n)
  have hv : Function.Injective v := by
    intro i j h
    have e := hu h
    simpa only [Nat.unpair_pair] using congrArg (fun n => (Nat.unpair n).2) e
  obtain ⟨n,hn⟩ := (hv.tendsto_cofinite.eventually ha).exists
  apply hn
  unfold v
  rw [ht]
  simpa only [Nat.unpair_pair] using hx (Nat.pair k n)

def Increasing (P : I → X → ℝ → ℝ → Prop) :=
  ∀ i x u v R S, v ≤ u → 0 ≤ R → R ≤ S → P i x u R → P i x v S

theorem radius {P : I → X → ℝ → ℝ → Prop} (grow : Increasing P)
    (h : ∀ t : I → X, ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ i in cofinite, P i (t i) (w.val i) R) :
    ∃ R : ℕ, ∀ m : ℕ, ∀ᶠ i in cofinite, ∀ x, P i x ((m:ℝ)*a.val i) R := by
  classical
  by_contra hn
  push Not at hn
  choose m hm using hn
  obtain ⟨t,ht⟩ := bad_selector a (fun k i x => ¬P i x ((m k:ℝ)*a.val i) k) hm
  obtain ⟨w,R,hr,he⟩ := h t
  obtain ⟨k,hk⟩ := exists_nat_ge R
  obtain ⟨i,hi,hp,hw⟩ := ((ht k).and_eventually
    (he.and (w.faster ((m k:ℝ)+1) (by positivity)))).exists
  apply hi
  exact grow _ _ _ _ _ _ ((mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) (a.positive i).le).trans hw) hr hk hp

theorem common {P : I → X → ℝ → ℝ → Prop} (grow : Increasing P)
    (h : ∀ t : I → X, ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧
      ∀ᶠ i in cofinite, P i (t i) (w.val i) R) :
    ∃ w : Witness a, ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in cofinite, ∀ x, P i x (w.val i) R := by
  classical
  obtain ⟨R,hR⟩ := radius grow h
  let Q (i : I) (m : ℕ) := ∀ x, P i x ((m:ℝ)*a.val i) R
  let f (i) := Nat.findGreatest (Q i) ⌊a.val i⌋₊
  have hf : Tendsto f cofinite atTop := by
    apply tendsto_atTop.mpr
    intro n
    filter_upwards [hR n,a.proper.diverge.eventually (eventually_ge_atTop (n:ℝ))] with i hi hn
    exact Nat.le_findGreatest (Nat.le_floor hn) hi
  have ht : Tendsto (fun i => (f i:ℝ)) cofinite atTop := tendsto_natCast_atTop_atTop.comp hf
  let w : Witness a := {
    val i := (f i:ℝ) * a.val i
    nonneg i := mul_nonneg (Nat.cast_nonneg _) (a.positive i).le
    faster M _ := (ht.eventually (eventually_ge_atTop M)).mono
      (fun i hi => mul_le_mul_of_nonneg_right hi (a.positive i).le) }
  refine ⟨w,R,Nat.cast_nonneg _,?_⟩
  filter_upwards [hR 0] with i hi
  exact Nat.findGreatest_spec (P:=Q i) (Nat.zero_le ⌊a.val i⌋₊) hi

end HaefligerThurston.ThinArray.Slit.Uniform
