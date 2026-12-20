import EvaluationPostMap
import EvaluationAllMatches
/-!
# Uniform estimates on pairs of nearby diffeomorphisms

An eventual statement here has exactly one finite order threshold L and
one polynomial width cost controlling the allowed time. Finite families
may be combined before extracting these two thresholds.
-/
noncomputable section
namespace HaefligerThurston.Post
open Evaluation Width Smooth Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

structure Batch (ι : Type) [Fintype ι] where
  g : Bool → Evaluation.Input ι
  u : Param
  w : Param

def data (p : Batch ι) : Data ι (Two ι) := sample p.g p.u p.w

def near (ι : Type) [Fintype ι] [DecidableEq ι] : Filter (Batch ι) where
  sets := {s | ∃ L c, Cheap c ∧ ∀ p, Low (data p) L → SmallAt (data p) c → p ∈ s}
  univ_sets := ⟨0,_,Cheap.const le_rfl,fun _ _ _ => Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨l,c,hc,h⟩ e
    exact ⟨l,c,hc,fun p hp hq => e (h p hp hq)⟩
  inter_sets := by
    rintro u v ⟨l,c,hc,h⟩ ⟨m,b,hb,k⟩
    refine ⟨max l m,_,hc.add hb,fun p hp hq => ?_⟩
    exact ⟨h _ (hp.down (le_max_left ..))
      (hq.weaken (fun w => le_add_of_nonneg_right (hb.nn w))),
      k _ (hp.down (le_max_right ..))
      (hq.weaken (fun w => le_add_of_nonneg_left (hc.nn w)))⟩

lemma near_iff {P : Batch ι → Prop} :
    (∀ᶠ p in near ι, P p) ↔ ∃ L c, Cheap c ∧
      ∀ p, Low (data p) L → SmallAt (data p) c → P p := Iff.rfl

lemma low_later (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    ∀ᶠ p in near ι, Low (data p) r :=
  near_iff.mpr ⟨r,_,Cheap.const le_rfl,fun _ h _ => h⟩

lemma time_later (ι : Type) [Fintype ι] [DecidableEq ι] {c : Param → ℝ} (hc : Cheap c) :
    ∀ᶠ p in near ι, p.u.val * c p.w ≤ 1 :=
  near_iff.mpr ⟨0,c,hc,fun _ _ h => h⟩

lemma time_small (ι : Type) [Fintype ι] [DecidableEq ι] {c : Param → ℝ} (hc : Cheap c)
    {e : ℝ} (he : 0 < e) :
    ∀ᶠ p in near ι, c p.w * p.u.val ≤ e := by
  filter_upwards [time_later ι ((Cheap.const (inv_pos.mpr he).le).mul hc)] with p hp
  have := mul_le_mul_of_nonneg_left hp he.le
  rw [mul_left_comm,←mul_assoc e, mul_inv_cancel₀ he.ne',one_mul,mul_one,mul_comm] at this
  exact this

def Rate (n : ℕ) (f : Batch ι → ℝ) :=
  ∃ b, Cheap b ∧ ∀ᶠ p in near ι, f p ≤ b p.w * p.u.val^n

namespace Rate
variable {m n : ℕ} {f g : Batch ι → ℝ}

lemma weaken (h : Rate n f) (e : m ≤ n) : Rate m f := by
  obtain ⟨b,hb,k⟩ := h
  refine ⟨b,hb,?_⟩
  filter_upwards [k] with p hp
  exact hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one p.u.property.1.le
    p.u.property.2 e) (hb.nn _))

lemma mono (h : Rate n f) (e : ∀ᶠ p in near ι, g p ≤ f p) : Rate n g := by
  obtain ⟨b,hb,k⟩ := h
  exact ⟨b,hb,by filter_upwards [e,k] with p a d;exact a.trans d⟩

lemma add (h : Rate n f) (l : Rate n g) : Rate n (fun p => f p + g p) := by
  obtain ⟨b,hb,k⟩ := h
  obtain ⟨c,hc,u⟩ := l
  refine ⟨_,hb.add hc,?_⟩
  filter_upwards [k,u] with p hp hq
  rw [add_mul];exact add_le_add hp hq

lemma scale (h : Rate n f) {C : ℝ} (hC : 0 ≤ C) : Rate n (fun p => C * f p) := by
  obtain ⟨b,hb,k⟩ := h
  refine ⟨_,(Cheap.const hC).mul hb,?_⟩
  filter_upwards [k] with p hp
  rw [mul_assoc];exact mul_le_mul_of_nonneg_left hp hC

lemma small (h : Rate n f) (hn : 1 ≤ n) {e : ℝ} (he : 0 < e) :
    ∀ᶠ p in near ι, f p ≤ e := by
  obtain ⟨b,hb,k⟩ := h.weaken hn
  filter_upwards [k,time_small ι hb he] with p hp hq
  rw [pow_one] at hp
  exact hp.trans hq

lemma absorb (h : Rate (n+1) f) : ∀ᶠ p in near ι, f p ≤ p.u.val^n := by
  obtain ⟨b,hb,k⟩ := h
  filter_upwards [k,time_small ι hb zero_lt_one] with p hp hq
  rw [pow_succ',←mul_assoc] at hp
  exact hp.trans (mul_le_of_le_one_left (pow_nonneg p.u.property.1.le _) hq)

lemma root (h : Rate 1 f) : ∀ᶠ p in near ι, f p ≤ Real.sqrt p.u.val := by
  obtain ⟨b,hb,k⟩ := h
  filter_upwards [k,time_small ι (hb.mul hb) zero_lt_one] with p hp hq
  rw [pow_one] at hp
  apply hp.trans
  apply Real.le_sqrt_of_sq_le
  have he := mul_le_mul_of_nonneg_right hq p.u.property.1.le
  rw [mul_pow,sq (b p.w),sq p.u.val,←mul_assoc]
  simpa only [one_mul] using he

end Rate
end HaefligerThurston.Post
