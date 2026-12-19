import EvaluationPostActors
/-!
# Smoothing can also pay for the supremum-to-Sobolev conversion

With any prescribed offset e the output through order r requires the
normalized inputs only through r-e. The extra e derivatives are added
to the same time exponent, independent of r.
-/
noncomputable section
namespace HaefligerThurston.Post
open Width Smooth Rapid Evaluation Filter

variable {ι I : Type} [Fintype ι] [DecidableEq ι] {G : Family ι}
  {n e d k : ℕ} {B C : ℕ → Param → ℝ} {p : Batch ι} {g : GroupOf ι}

def Shifted (e d : ℕ) (B : ℕ → Param → ℝ) (p : Batch ι) (g : GroupOf ι) :=
  ∀ r : ℕ, ∀ M : ℝ, 1 ≤ M → High (data p) 1 (r-e) 0 M →
    gauge g r ≤ B r p.w * p.u.val⁻¹^d * M

def Boost (e : ℕ) (G : Family ι) :=
  ∃ d B, Price B ∧ ∀ᶠ p in near ι, Shifted e d B p (G p)

lemma Shifted.increase (h : Shifted e d B p g) (hb : Price B) (hd : d ≤ k)
    (hc : ∀ r w, B r w ≤ C r w) : Shifted e k C p g := by
  intro r M hM hu
  have hz := Cheap.width p.u
  exact (h r M hM hu).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul (hc r _) (pow_le_pow_right₀ hz hd) (zero_le_one.trans (one_le_pow₀ hz))
      (((hb r).nn _).trans (hc r _))) (zero_le_one.trans hM))

lemma smooth_boost [Nonempty ι] (P : Device (Space ι)) (n e : ℕ) (h : Lost G) :
    Boost e (Post.smooth P n G) := by
  obtain ⟨L,c,hc,q⟩ := h
  choose b hb hv using q
  let B := fun r w => P.cost n (min (L+e) r) * b (r-(L+e)) w
  refine ⟨L+e,B,fun r => (Cheap.const (P.cost_nn ..)).mul (hb _), ?_⟩
  filter_upwards [low_later ι L,time_later ι hc] with p hl ht
  intro r M hM hhigh
  have hu := high_down hhigh hl hM
  have h1 := hv (r-(L+e)) p M hM hl ht
    (by rw [show r-(L+e)+L=max (r-e) L by omega]; exact hu)
  have h2 := P.high (G p) n (r-(L+e)) (min (L+e) r) p.u
  rw [show r-(L+e)+min (L+e) r=r by omega] at h2
  have h3 := pow_le_pow_right₀ (Cheap.width p.u) (min_le_left (L+e) r)
  have h4 := P.cost_nn n (min (L+e) r)
  apply h2.trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left h3 h4) h1 (gauge_nn ..)
    (mul_nonneg h4 (zero_le_one.trans (one_le_pow₀ (Cheap.width p.u))))).trans
  unfold B
  exact le_of_eq (by ring)

lemma Boost.list [Fintype I] {F : I → Family ι} (h : ∀ i, Boost e (F i)) :
    ∃ d B, Price B ∧ ∀ᶠ p in near ι, ∀ i, Shifted e d B p (F i p) := by
  choose k C hc he using h
  let d := ∑ i, k i
  let B := fun r w => ∑ i, C i r w
  have hb : Price B := fun r => Cheap.sum (g:=fun i => C i r) (fun i _ => hc i r)
  refine ⟨d,B,hb,?_⟩
  rw [eventually_all]
  intro i
  filter_upwards [he i] with p hp
  exact hp.increase (hc i)
    (Finset.single_le_sum (f:=k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ _))
    (fun r w => Finset.single_le_sum (f:=fun i => C i r w)
      (fun j _ => (hc j r).nn _) (Finset.mem_univ _))

def Strong (e d : ℕ) (B : ℕ → Param → ℝ) (r : ℕ) (p : Batch ι) (g : GroupOf ι) :=
  Inside g.val (1+p.w.val+p.u.val) ∧ 2*gauge g (r+1) ≤ Real.sqrt p.u.val ∧ Shifted e d B p g

open Hopf Evaluation.Slots
variable {X Y : Type} {Q : Rewrite.Plan X Y} {a b c : X → Family ι} {f : Y → Family ι}
  {x : Family ι}

theorem Tagged.strengthen (h : Tagged Q n x a b c f) (hn : 0 < n)
    (ha : ∀ i, Boost e (a i)) (hb : ∀ i, Boost e (b i)) (hc : ∀ i, Boost e (c i))
    (hf : ∀ i, Boost e (f i)) (I : Finset X) (K : Finset Y) (r : ℕ) :
    ∃ d B, Price B ∧ ∀ᶠ p in near ι,
      Cut Q I K (fun y => y=x ∨ Strong e d B r p (y p))
        (fun y => Fine n r p (y p)) x a b c f := by
  let V : (↥I ⊕ ↥I ⊕ ↥I ⊕ ↥K) → Family ι := Sum.elim (fun i => a i.val)
    (Sum.elim (fun i => b i.val) (Sum.elim (fun i => c i.val) (fun i => f i.val)))
  have hv (i) : Boost e (V i) := by
    rcases i with i|i|i|i
    · exact ha _
    · exact hb _
    · exact hc _
    · exact hf _
  obtain ⟨d,B,hB,w⟩ := Boost.list hv
  obtain ⟨l,C,_,s⟩ := h.cut hn I K r
  refine ⟨d,B,hB,?_⟩
  filter_upwards [w,s] with p v q
  refine ⟨Or.inl rfl,?_,?_,?_,?_,q.recovery,q.left,q.right,q.merge,q.rel⟩
  · intro i hi
    exact Or.inr ⟨(q.first i hi).1,(q.first i hi).2.1,v (.inl ⟨i,hi⟩)⟩
  · intro i hi
    exact Or.inr ⟨(q.second i hi).1,(q.second i hi).2.1,v (.inr (.inl ⟨i,hi⟩))⟩
  · intro i hi
    exact Or.inr ⟨(q.product i hi).1,(q.product i hi).2.1,v (.inr (.inr (.inl ⟨i,hi⟩)))⟩
  · intro i hi
    exact Or.inr ⟨(q.pair i hi).1,(q.pair i hi).2.1,v (.inr (.inr (.inr ⟨i,hi⟩)))⟩

end HaefligerThurston.Post
