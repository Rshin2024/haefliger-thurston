import TameChain

/-! Size through n+1 with a weight on the derivative of the displacement.
At scale t the first derivative has weight one. This form gives a linear
estimate in the high norm after undoing the common scaling. -/
noncomputable section
namespace HaefligerThurston.Tame
open HaefligerThurston.Rapid
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {t a b : ℝ} {n : ℕ} {g h : Diff E}

structure Bound (t : ℝ) (n : ℕ) (g : Diff E) (a : ℝ) : Prop where
  value : ∀ x, ‖move g x‖ ≤ a
  higher : Scaled t (fderiv ℝ (move g)) n a

lemma Bound.nn (h : Bound t n g a) : 0 ≤ a := h.higher.nonneg

lemma Bound.mono (h : Bound t n g a) {m : ℕ} (hm : m ≤ n) (e : a ≤ b) : Bound t m g b :=
  ⟨fun x => (h.value x).trans e,h.higher.mono hm e⟩

lemma Bound.of_size (ht : 0 < t) (hu : t ≤ 1) (p : Size (move g) (n+1) a) :
    Bound t n g a :=
  ⟨fun x => (p x).value,Scaled.of_size ht.le hu (fun x => (p x).next)⟩

lemma Bound.one : Bound t n (1 : Diff E) 0 := by
  refine ⟨fun x => (Size.one 0 x).value,fun i _ x => ?_⟩
  have e := (Size.one (i+1) (E:=E) x).next i le_rfl
  rw [e.antisymm (norm_nonneg _),mul_zero]

lemma Bound.mul (ht : 0 < t) (p : Bound t n g a) (q : Bound t n h b) :
    Bound t n (g*h) (chain (n+1)*a*(b+1)^(n+1)+b) := by
  have ha := p.nn
  have hb := q.nn
  constructor
  · intro x
    rw [move_mul,Pi.add_apply]
    apply (norm_add_le _ _).trans
    apply add_le_add _ (q.value x)
    apply (p.value _).trans
    have c := chain_ge (n+1)
    apply (le_mul_of_one_le_left ha c).trans
    exact le_mul_of_one_le_right (by positivity)
      (one_le_pow₀ (le_add_of_nonneg_left hb))
  · have hu := (smooth_move g).comp (smooth h)
    have hv := smooth_move h
    have e : fderiv ℝ (move (g*h)) =
        fderiv ℝ (move g ∘ act h) + fderiv ℝ (move h) := by
      funext x
      rw [move_mul,fderiv_add (hu.differentiable (by simp) x) (hv.differentiable (by simp) x)]
      rfl
    rw [e]
    exact (p.higher.compose_d ht (smooth_move g) (smooth h)
      (le_add_of_nonneg_left hb) (q.higher.act ht.le)).add ht.le
      (hu.fderiv_right (by simp)) (hv.fderiv_right (by simp)) q.higher

lemma Bound.unscale (ht : 0 < t) (hu : t ≤ 1) (p : Bound t n g a)
    (d : a ≤ b * t^n) : Size (move g) (n+1) b := by
  intro x i hi
  cases i with
  | zero =>
    have hb := nonneg_of_mul_nonneg_left (p.nn.trans d) (pow_pos ht n)
    rw [norm_iteratedFDeriv_zero]
    exact (p.value _).trans (d.trans (mul_le_of_le_one_right hb (pow_le_one₀ ht.le hu)))
  | succ i =>
    rw [←norm_iteratedFDeriv_fderiv]
    exact p.higher.unscale ht hu d x _ (Nat.le_of_succ_le_succ hi)

end HaefligerThurston.Tame
