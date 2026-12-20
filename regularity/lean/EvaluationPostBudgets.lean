import EvaluationPostScale
/-!
# Simultaneous budgets for finite test sets

One exponent pays for all orders, even with several distinct evaluation
templates. A factor two is reserved in both low estimates for rescaling.
-/
noncomputable section
namespace HaefligerThurston.Post
open Rapid Evaluation Width Smooth Filter
variable {ι I : Type} [Fintype ι] [DecidableEq ι]
  {d e n : ℕ} {B C : ℕ → Param → ℝ} {p : Batch ι} {g : Diff (Space ι)}

lemma Pays.increase (h : Pays d B p g) (hb : Price B) (hd : d ≤ e)
    (hc : ∀ r w, B r w ≤ C r w) : Pays e C p g := by
  intro r M hM hu
  have hz := Cheap.width p.u
  exact (h r M hM hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hc r _) (pow_le_pow_right₀ hz hd) (zero_le_one.trans (one_le_pow₀ hz))
      (((hb r).nn _).trans (hc r _))) (zero_le_one.trans hM))

def Basic (d : ℕ) (B : ℕ → Param → ℝ) (r : ℕ) (p : Batch ι) (g : Diff (Space ι)) :=
  Inside g.val (1+p.w.val+p.u.val) ∧ 2*gauge g (r+1) ≤ Real.sqrt p.u.val ∧ Pays d B p g

def Fine (n r : ℕ) (p : Batch ι) (g : Diff (Space ι)) :=
  Inside g.val (1+p.w.val+p.u.val) ∧ 2*gauge g r ≤ p.u.val^(n-1)

theorem Ordinary.list [Fintype I] {F : I → Family ι} (h : ∀ i, Ordinary (F i)) (r : ℕ) :
    ∃ d B, Price B ∧ ∀ᶠ p in near ι, ∀ i, Basic d B r p (F i p) := by
  choose k C hc he using fun i => (h i).high
  let d := ∑ i, k i
  let B := fun r w => ∑ i, C i r w
  have hb : Price B := fun r => Cheap.sum (g:=fun i => C i r) (fun i _ => hc i r)
  refine ⟨d,B,hb,?_⟩
  rw [eventually_all]
  intro i
  have a := (((h i).low (r+1)).scale (by norm_num : (0:ℝ) ≤ 2)).root
  filter_upwards [he i,a] with p hp hl
  exact ⟨(h i).inside p,hl,hp.increase (hc i)
    (Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    (fun r w => Finset.single_le_sum (f:=fun i => C i r w)
      (fun j _ => (hc j r).nn _) (Finset.mem_univ _))⟩

theorem Tiny.list [Fintype I] {F : I → Family ι} (hn : 0 < n)
    (h : ∀ i, Tiny n (F i)) (r : ℕ) :
    ∀ᶠ p in near ι, ∀ i, Fine n r p (F i p) := by
  cases n with
  | zero => omega
  | succ n =>
    rw [eventually_all]
    intro i
    have a := (((h i).2 r).scale (by norm_num : (0:ℝ) ≤ 2)).absorb
    filter_upwards [a] with p hp
    exact ⟨(h i).1 p,hp⟩

theorem Ordinary.on_finset (S : Finset (Family ι)) (h : ∀ x ∈ S, Ordinary x) (r : ℕ) :
    ∃ d B, Price B ∧ ∀ᶠ p in near ι, ∀ x ∈ S, Basic d B r p (x p) := by
  obtain ⟨d,B,hb,e⟩ := Ordinary.list (F:=fun x : S => x.val) (fun x => h _ x.property) r
  exact ⟨d,B,hb,by filter_upwards [e] with p hp;exact fun x hx => hp ⟨x,hx⟩⟩

theorem Tiny.on_finset (S : Finset (Family ι)) (hn : 0 < n)
    (h : ∀ x ∈ S, Tiny n x) (r : ℕ) :
    ∀ᶠ p in near ι, ∀ x ∈ S, Fine n r p (x p) := by
  have e := Tiny.list (F:=fun x : S => x.val) hn (fun x => h _ x.property) r
  filter_upwards [e] with p hp
  exact fun x hx => hp ⟨x,hx⟩

end HaefligerThurston.Post
