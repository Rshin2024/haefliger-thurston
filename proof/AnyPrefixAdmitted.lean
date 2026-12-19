import AnyPrefixClock
/-!
# Admissibility of every bounded expression

Every bounded word in the raw letters and their inverses fixes the
complement of the same ball. Its low gauge and all required Sobolev
orders are estimated independently, using the same word-length budget.
-/
noncomputable section
namespace HaefligerThurston.DimPrefix

variable {dim : ℕ}

open Hopf.Rewrite Rapid Tame Factor.Concrete MeasureTheory Post Post.Dimension
open HaefligerThurston.Prefix

variable {A : (HaefligerThurston.DimGroup dim) → Prop} {g : (HaefligerThurston.DimGroup dim)} {n L i k d nMin : ℕ} {σ H : ℝ}

lemma support (h : Bounded A k g) (inside : ∀ x, A x → Inside x.val (stageRadius i).val) :
    Inside g.val (stageRadius i).val := by
  induction h with
  | one => exact fun _ _ => rfl
  | var e => exact inside _ e
  | mul _ _ hx hy =>
    have e := hx.mul hy
    rw [max_self] at e
    exact e
  | inv _ hx => exact hx.inv
  | mono _ _ hx => exact hx

lemma low_bound (hL : 1 ≤ L) (hs : 0 < σ) (hu : σ ≤ 1)
    (hk : (k+1:ℝ)*wordCost (L-1)*σ ≤ 1)
    (h : Bounded A k g) (input : ∀ x, A x → gauge x L ≤ σ^24) :
    gauge g L ≤ σ^20 := by
  have hc := wordCost_ge (L-1)
  have hl : σ^24 ≤ σ := by simpa using pow_le_pow_of_le_one hs.le hu (by decide : 1 ≤ 24)
  have h₁ : (k+1:ℝ)*wordCost (L-1)*σ^24 ≤ 1 :=
    (mul_le_mul_of_nonneg_left hl (by positivity)).trans hk
  have h₂ : (k:ℝ)*wordCost (L-1)*σ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hc)) hs.le).trans hk
  obtain ⟨l,hlen,rfl,hp⟩ := letters h
  have he := list_bound (A:=A) l hlen hp (n:=L-1) (a:=σ^24) (M:=σ^24)
    (fun x hx => ⟨(gauge_mono x hL).trans (input x hx),by
      rw [Nat.sub_add_cancel hL];exact input x hx⟩) (by positivity) le_rfl h₁
  rw [Nat.sub_add_cancel hL] at he
  exact he.trans (calc
    _ = (k:ℝ)*wordCost (L-1)*σ*σ^23 := by ring
    _ ≤ σ^23 := mul_le_of_le_one_left (by positivity) h₂
    _ ≤ σ^20 := pow_le_pow_of_le_one hs.le hu (by decide))

variable {μ : Measure (HaefligerThurston.DimSpace dim)} (c : Calculus μ)

lemma bounded_admitted {M : ℕ → ℝ} (hmin : core (Fin (dim+2)) ≤ nMin) (hL : core (Fin (dim+2)) ≤ L)
    (hH : 1 ≤ H) (hg : ∀ x : (HaefligerThurston.DimGroup dim), inBall x → sob μ (core (Fin (dim+2))) x ≤ H * gauge x (core (Fin (dim+2))))
    (hs : 0 < σ) (ht : σ * threshold c d L H ^ (i+1) ≤ 1)
    (hk : k+1 ≤ 2^(d*(i+1))) (h : Bounded A k g)
    (inside : ∀ x, A x → Inside x.val (stageRadius i).val)
    (input : ∀ x, A x → gauge x L ≤ σ^24)
    (hm : ∀ n, 0 ≤ M n) (height : ∀ x, A x → ∀ n, sob μ n x ≤ M n) :
    Admitted μ nMin L i σ (fun n => upper c d n ^ (i+1) * M n) g := by
  have hL' : 1 ≤ L := (by unfold core;omega : 1 ≤ core (Fin (dim+2))).trans hL
  refine ⟨support h inside,low_bound hL' hs (time_le c hs ht) (low_clock c hk hs ht) h input,?_⟩
  intro n hn
  have e (x : (HaefligerThurston.DimGroup dim)) (hx : A x) : control μ n (H*σ^24) (M n) x := by
    have hball : inBall x := inside_enlarge (inside x hx) (stageRadius i).property.2
    exact ⟨hball,(hg x hball).trans (mul_le_mul_of_nonneg_left
      ((gauge_mono x hL).trans (input x hx)) (zero_le_one.trans hH)),
      height x hx n⟩
  apply (expressions c (hmin.trans hn) (by positivity : 0 ≤ H * σ^24)
    (hm n) (high_clock c hH hs ht) h (by omega) e).trans
  exact mul_le_mul_of_nonneg_right (upper_bound _ _ _ _) (hm n)

end HaefligerThurston.DimPrefix
