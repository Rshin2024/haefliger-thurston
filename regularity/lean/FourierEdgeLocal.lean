import FourierEdgeReturn
/-!
# The order-seventeen hypothesis and the eighth-power denominator on a single patch
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

open Summation
open scoped commutatorElement
variable {J : ℕ} {P : Rapid.Estimate (Space ι) 1 J}
  {a : Block ι} {f : Rapid.Diff (Space ι)} {L : Word (Lifts ι)} {K : ℕ→ℝ}


lemma divide {b c : ℝ} (hb : 0≤b) (hc : 0≤c) (hδ : 0<δ) (hu : δ≤1) :
    c*(δ^18*b)/δ^8 ≤ δ*(c+c*b) := by
  rw [div_le_iff₀ (by positivity)]
  calc
    _ = c*b*δ^18 := by ring
    _ ≤ c*b*δ^9 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hδ.le hu (by decide)) (by positivity)
    _ ≤ (c+c*b)*δ^9 :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hc) (by positivity)
    _ = _ := by ring

lemma Local.normalized (h : Local ρ d A E a) (hρ : 0<ρ) (r : ℕ) :
    Rapid.gauge (Rapid.linearChange (dilation ι hρ).symm a.2.val) r ≤ d*input ι hρ A r :=
  (Rapid.linear_gauge _ _ _).trans
    ((mul_le_mul_of_nonneg_left (h.small r) (Rapid.linearCost_nn ..)).trans_eq
      (by unfold input;ring))

theorem Local.word (h : Local ρ (δ^18) A E a) (ha : NN A) (e : Fits ε ρ P.outer)
    (m : Margin ε E V) (hd : 0<δ) (hu : δ≤1) (hs : δ≤P.star)
    (hp : δ*input ι e.pos A P.s ≤ P.c) :
    ∃ w : Word (Lifts ι), w.length≤J ∧ val w=read a ∧ accepts P.cut (result P e.pos A) δ V w := by
  let f := Rapid.linearChange (dilation ι e.pos).symm a.2.val
  have inside : Rapid.Inside f.val (↑(1:ℕ)) :=
    Rapid.linear_inside _ _ h.support (normalize_ball ι e.pos)
  have u : Rapid.gauge f P.s ≤ P.c*δ^17 := by
    apply (h.normalized e.pos P.s).trans
    exact (le_of_eq (by ring : δ^18*input ι e.pos A P.s=δ^17*(δ*input ι e.pos A P.s))).trans
      ((mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq (mul_comm ..))
  obtain ⟨w,l,v,q⟩ := P.factor f inside δ hd hs u
  refine ⟨onWord (insert a.1) (onWord (rescale e.pos) w),by simpa only [onWord,
    List.length_map] using l,?_,?_⟩
  · rw [val_map,read]
    apply congrArg (insert a.1)
    apply Subtype.ext
    rw [exact_word e w (fun t ht => ⟨(q _ ht).1,(q _ ht).2.1⟩),v]
    exact Rapid.linear_cancel (dilation ι e.pos).symm _
  · intro t ht
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ht
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    obtain ⟨h₁,h₂,b⟩ := q x hx
    constructor
    · apply back e h m h₁
      intro r hr
      refine (b r hr).1.trans ?_
      rw [mul_comm (P.C r)]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
        (mul_nonneg (P.positive.2.2 r).2.le (input_nn ι e.pos ha _))) hd.le
    · apply back e h m h₂
      intro r hr
      have c := (P.positive.2.2 r).2.le
      exact (b r hr).2.trans ((div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h.normalized e.pos _) c) (by positivity)).trans
          (divide (input_nn _ _ ha _) c hd hu))


end HaefligerThurston.Fourier.Edge
