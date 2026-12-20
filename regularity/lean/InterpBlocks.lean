import InterpMoving

/-! Interpolation from real linear actions closed under transpose. -/
noncomputable section
namespace HaefligerThurston.Interpolation
open Matrix

variable {d J n : Type} [Fintype n] [DecidableEq n] [Fintype d] [DecidableEq d]
abbrev Slots (J d n : Type) := Option J → Matrix d d ℝ →ₗ[ℝ] Matrix n n ℝ

def family (g : Slots J d n) (x : Matrix d d ℝ) (i : Option J) := g i x

def actions (g : Slots J d n) : Matrix d d ℝ →ₗ[ℝ] Arrays (Finset J) n where
  toFun x s := block (family g) s x
  map_add' x y := by funext s; simp [block,family,Finset.sum_add_distrib]
  map_smul' r x := by funext s; simp [block,family,Finset.smul_sum]

omit [Fintype d] [DecidableEq d] in
lemma block_trans (g : Slots J d n)
    (ht : ∀ i x, g i xᵀ = (g i x)ᵀ) (s : Finset J) (x : Matrix d d ℝ) :
    block (family g) s xᵀ = (block (family g) s x)ᵀ := by
  simp only [block,family,ht,transpose_sum]

omit [DecidableEq d] in
lemma block_bracket (g : Slots J d n)
    (hc : ∀ i j : Option J, i ≠ j → ∀ x y, Commute (g i x) (g j y))
    (hb : ∀ i x y, g i (x*y-y*x) = g i x * g i y - g i y * g i x)
    (x y : Matrix d d ℝ) :
    actions g (x*y-y*x) = actions g x * actions g y - actions g y * actions g x := by
  classical
  funext s
  change block (family g) s (x*y-y*x) = block (family g) s x * block (family g) s y -
    block (family g) s y * block (family g) s x
  induction s using Finset.induction_on with
  | empty => simp [block]
  | @insert i s hi ih =>
    have he (x y : Matrix d d ℝ) :
        g (some i) x * block (family g) s y = block (family g) s y * g (some i) x := by
      unfold block family
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j hj
      exact (hc (some i) (some j) (fun e => hi ((Option.some.inj e).symm ▸ hj)) x y).eq
    have h (z : Matrix d d ℝ) :
        block (family g) (insert i s) z = g (some i) z + block (family g) s z := by
      simp only [block, Finset.sum_insert hi, family]
    rw [h,h,h,hb,ih]
    simp only [mul_add,add_mul,he]
    abel

variable [Fintype J] [DecidableEq J]

theorem currents_of_vectors (g : Slots J d n) (r : ℝ)
    (hc : ∀ i j : Option J, i ≠ j → ∀ x y, Commute (g i x) (g j y))
    (hb : ∀ i x y, g i (x*y-y*x) = g i x * g i y - g i y * g i x)
    (ht : ∀ i x, g i xᵀ = (g i x)ᵀ)
    (fixed : ∀ s : Finset J, ∀ v : n → ℝ, (∀ x : Matrix d d ℝ,
        (g none x + block (family g) s x) *ᵥ v = (r*x.trace) • v) → v = 0)
    (moves : ∀ s : Finset J, ∀ v : n → ℝ,
        (∀ x : Matrix d d ℝ, x.trace = 0 → block (family g) s x *ᵥ v = 0) →
        ∀ x, block (family g) s x *ᵥ v = 0) :
    CanSeparate (family g) (fun x => r*x.trace) := by
  have ht' : ∀ x s, actions g xᵀ s = (actions g x s)ᵀ := fun x s => block_trans g ht s x
  obtain ⟨P,hP,h⟩ := moving_projection (actions g) ht' moves
  have base (s : Finset J) (T : Subalgebra ℝ (Matrix n n ℝ × ℝ)) :
      (∀ x, (family g x none + block (family g) s x, r*x.trace) ∈ T) →
        ((0:Matrix n n ℝ), (1:ℝ)) ∈ T := by
    refine anchor_separation _ _ Matrix.transpose ?_ ?_ (fixed s) T
    · intro x; simp only [ht,block_trans g ht,transpose_add]
    · intro x;rw [trace_transpose]
  obtain ⟨l,hl,m,hm,c,w,st⟩ := exists_static_of_distinguished_target
    (family g) (fun x => r*x.trace) (traceZero d) P hc base
    (traceless_mem_distinguished_pairs (actions g) (block_bracket g hc hb)) hP h
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  exact st.interpolate hl
end HaefligerThurston.Interpolation
