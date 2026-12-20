import FiniteCritical.LowComm

/-!
A uniform ordered-product estimate. The budget is chosen before the input.
Every intermediate inverse is taken in the compactly supported diffeomorphism group.
-/
noncomputable section
namespace Critical.Low
open FiniteOrderTools.Rapid Filter
open scoped ContDiff Topology commutatorElement

variable {E J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r N : ℕ} {K τ ε : ℝ} {f l : J → Diff E} {F L : Diff E}

def pairCoeff (r : ℕ) (K : ℝ) := K + K * (1 + Calculus.cost r)
def invCoeff (r : ℕ) (K : ℝ) := 2 * Calculus.cost r * pairCoeff r K
def countCoeff (N : ℕ) (K : ℝ) := (N : ℝ)*K+1
def shiftCoeff (r N : ℕ) (K : ℝ) :=
  countCoeff N K + invCoeff r K * (1 + Calculus.cost r)
def stepCoeff (r N : ℕ) (K : ℝ) :=
  (Calculus.cost r + 1) * K * shiftCoeff r N K +
    taylorCost r * K^3 * (1 + Calculus.cost r)

/-- All constraints are positive upper bounds on fixed multiples of the step. -/
structure Budget (r N : ℕ) (K τ : ℝ) : Prop where
  big : 1 ≤ K
  pos : 0 < τ
  tiny : τ ≤ 1
  seed : K*τ ≤ 1/32
  inv : invCoeff r K * τ ≤ 1
  count : countCoeff N K * τ ≤ 1
  shift : shiftCoeff r N K * τ ≤ 1
  error : N * stepCoeff r N K * τ ≤ 1

lemma spend (a : ℝ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), a*t ≤ c := by
  have h : Tendsto (fun t : ℝ => a*t) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    have e : Tendsto (fun t : ℝ => t) (𝓝[>] (0:ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [mul_zero] using e.const_mul a
  exact h.eventually_le_const hc

lemma choose_step (r N : ℕ) (hK : 1 ≤ K) {d : ℝ} (hd : 0 < d) :
    ∃ τ : ℝ, Budget r N K τ ∧ N * stepCoeff r N K * τ ≤ d := by
  have h : ∀ᶠ t in 𝓝[>] (0:ℝ), Budget r N K t ∧ N * stepCoeff r N K * t ≤ d := by
    filter_upwards [self_mem_nhdsWithin,spend 1 zero_lt_one,
      spend K (by norm_num : (0:ℝ) < 1/32),spend (invCoeff r K) zero_lt_one,
      spend (countCoeff N K) zero_lt_one,spend (shiftCoeff r N K) zero_lt_one,
      spend (N * stepCoeff r N K) zero_lt_one,spend (N * stepCoeff r N K) hd]
      with t ht h1 h2 h3 h4 h5 h6 h7
    exact ⟨⟨hK,ht,by simpa only [one_mul] using h1,h2,h3,h4,h5,h6⟩,h7⟩
  exact h.exists

lemma mul_cost {u v : Diff E} {a b t : ℝ} (hu : Size (move u) r (a*t))
    (hv : Size (move v) r (b*t)) (hs : b*t ≤ 1) :
    Size (move (u*v)) r ((b+a*(1+Calculus.cost r))*t) := by
  have H := Calculus.product ((smooth u).of_le (by simp)) ((smooth v).of_le (by simp))
    (show Size (act u-id) r (a*t) from hu) (show Size (act v-id) r (b*t) from hv) hs
  have A := (hu 0).nonneg
  have d := Calculus.cost_nonneg r
  exact grow H le_rfl ((add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl _) (mul_le_of_le_one_right d hs)) A)).trans_eq (by ring))

lemma sub_cost {g : E → E} {u : Diff E} {a b : ℝ}
    (hg : ContDiff ℝ ∞ g) (sg : Size g r a)
    (su : Size (move u) r b) (hs : b ≤ 1) :
    Size (g ∘ act u) r (a*(1+Calculus.cost r)) := by
  have d := Calculus.cost_nonneg r
  intro x
  exact (Calculus.comp (hg.of_le (by simp)) ((smooth u).of_le (by simp))
    (sg _) (su x) hs).mono le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (le_refl _) (mul_le_of_le_one_right d hs)) ((sg 0).nonneg))

namespace Budget
variable (D : Budget r N K τ) (h : Fixed r K τ F) (q : Moving r K τ ε F L)
    (e : ε ≤ τ^2)

include D in
lemma nn : 0 ≤ K := zero_le_one.trans D.big

include D in
lemma step_nn : 0 ≤ stepCoeff r N K := by
  have a := D.nn
  have b := Calculus.cost_nonneg r
  have c := zero_le_one.trans (taylorCost_ge r)
  unfold stepCoeff shiftCoeff countCoeff invCoeff pairCoeff
  positivity

include D h q e in
lemma inverse_size :
    Size (move (L*F)⁻¹) r (invCoeff r K * τ) := by
  have h0 : K*τ ≤ 1 := D.seed.trans (by norm_num)
  have sf := grow h.bound (by omega : r ≤ r+2) le_rfl
  have sl := grow q.bound (by omega : r ≤ r+2) (scaled_small D.nn D.pos e)
  have sz : Size (move (L*F)) r (pairCoeff r K * τ) := mul_cost sl sf h0
  have he : Function.LeftInverse (act (L*F)) (act (L*F)⁻¹) := fun x => smul_inv_smul _ _
  rw [invCoeff,mul_assoc]
  exact Calculus.inverse ((smooth _).of_le (by simp)) ((smooth _).of_le (by simp))
    he sz (by rw [← mul_assoc]; exact D.inv)


include D h q e in
lemma local_error [CompleteSpace E] {V : Diff E}
    (hv : Size (move V) r (countCoeff N K*τ)) :
    Size (move (⁅F,L⁆ * V) - (core F L + move V)) r (stepCoeff r N K*τ*ε) := by
  let U := (L*F)⁻¹ * V
  have su : Size (move U) r (shiftCoeff r N K*τ) :=
    mul_cost (D.inverse_size h q e) hv D.count
  have sc := core_smooth F L
  have sv := rem_smooth (smooth_move L) F
  have ss := Calculus.drift (sc.of_le (by simp)) ((smooth U).of_le (by simp))
    (lower q.lead) su D.shift
  have se := sub_cost sv (rem_bound h q D.pos (D.seed.trans (by norm_num))) su D.shift
  have bound := size_sub (((sc.comp (smooth U)).sub sc).of_le (by simp))
    ((sv.comp (smooth U)).of_le (by simp)) ss se
  have e1 : move (⁅F,L⁆*V) - (core F L + move V) =
      core F L ∘ act U - core F L - rem (move L) F ∘ act U := by
    rw [contribution h q V]
    funext x
    simp only [Pi.add_apply, Pi.sub_apply, Function.comp_apply, U]
    abel
  rw [e1]
  exact grow bound le_rfl (le_of_eq (by unfold stepCoeff;ring))
end Budget

def total (xs : List J) (f l : J → Diff E) : E → E :=
  (xs.map fun i => core (f i) (l i)).sum

lemma total_smooth (xs : List J) (f l : J → Diff E) : ContDiff ℝ ∞ (total xs f l) := by
  induction xs with
  | nil => exact contDiff_const
  | cons j xs ih =>
    rw [total,List.map_cons,List.sum_cons]
    exact (core_smooth _ _).add ih

lemma total_bound (hs : ∀ j, Moving r K τ ε (f j) (l j)) (xs : List J) :
    Size (total xs f l) r (xs.length*K*ε) := by
  induction xs with
  | nil =>
    intro x i hi
    simp [total]
  | cons j xs ih =>
    have b := size_add ((core_smooth _ _).of_le (by simp))
      ((total_smooth xs f l).of_le (by simp))
      (grow (hs j).lead (Nat.le_succ _) le_rfl) ih
    rw [total,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_succ]
    exact grow b le_rfl (le_of_eq (by ring))

section Ordered
variable (D : Budget r N K τ) (h : ∀ j, Fixed r K τ (f j))
  (q : ∀ j, Moving r K τ ε (f j) (l j)) (he : 0 ≤ ε) (e : ε ≤ τ^2)

include D q he e in
lemma bound_of_error (xs : List J) (hN : xs.length ≤ N)
    (err : Size (move (Word.word xs f l) - total xs f l) r
      (xs.length * stepCoeff r N K * τ * ε)) :
    Size (move (Word.word xs f l)) r (countCoeff N K*τ) := by
  have ht := total_smooth xs f l
  have sz := size_add (f:=move (Word.word xs f l) - total xs f l) (((smooth_move _).sub ht).of_le (by simp)) (ht.of_le (by simp))
    err (total_bound q xs)
  rw [sub_add_cancel] at sz
  have le : (xs.length : ℝ) ≤ N := by exact_mod_cast hN
  have he1 : ε ≤ τ := e.trans (by rw [sq];exact mul_le_of_le_one_right D.pos.le D.tiny)
  have ce : (xs.length : ℝ) * stepCoeff r N K * τ ≤ 1 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right le D.step_nn) D.pos.le).trans D.error
  refine grow sz le_rfl ?_
  rw [countCoeff,add_mul,one_mul, add_comm _ τ]
  exact add_le_add ((mul_le_of_le_one_left he ce).trans he1)
    (mul_le_mul (mul_le_mul_of_nonneg_right le D.nn) he1 he
      (mul_nonneg (by positivity) D.nn))

include D h q he e in
lemma word_error [CompleteSpace E] (xs : List J) (hN : xs.length ≤ N) :
    Size (move (Word.word xs f l) - total xs f l) r
      (xs.length * stepCoeff r N K * τ * ε) := by
  induction xs with
  | nil =>
    have E0 : total ([] : List J) f l = 0 := rfl
    rw [Word.word_nil,E0,sub_zero,List.length_nil,Nat.cast_zero,zero_mul,zero_mul,zero_mul]
    exact Size.one r
  | cons j xs ih =>
    have hx : xs.length ≤ N := (Nat.le_succ xs.length).trans hN
    have hv := ih hx
    have bs := bound_of_error D q he e xs hx hv
    have err := D.local_error (h j) (q j) e bs
    have sh := smooth_move (Word.word xs f l)
    have sz := size_add (((smooth_move _).sub ((core_smooth _ _).add sh)).of_le (by simp))
      ((sh.sub (total_smooth xs f l)).of_le (by simp)) err hv
    have iden : move (Word.word (j::xs) f l) - total (j::xs) f l =
        (move (⁅f j,l j⁆ * Word.word xs f l) -
          (core (f j) (l j) + move (Word.word xs f l))) +
        (move (Word.word xs f l) - total xs f l) := by
      rw [Word.word_cons, total, List.map_cons,List.sum_cons]
      change _ - (_ + total xs f l) = _
      abel
    rw [iden,List.length_cons,Nat.cast_succ]
    exact grow sz le_rfl (le_of_eq (by ring))

include D h q in
lemma word_support (xs : List J) :
    Inside (Word.word xs f l).val (3/8) := by
  induction xs with
  | nil => exact fun _ _ => rfl
  | cons j xs ih =>
    have hh := (comm_support (h j) (q j) D.seed).mul ih
    rw [max_self] at hh
    exact hh
end Ordered

def order (J : Type) [Fintype J] := (Finset.univ : Finset J).toList

@[simp] theorem order_length (J : Type) [Fintype J] : (order J).length = Fintype.card J := by
  rw [order,Finset.length_toList,Finset.card_univ]

theorem total_sum [Fintype J] {p : E → E}
    (h : ∀ x, ∑ j, core (f j) (l j) x = p x) :
    total (order J) f l = p := by
  rw [total, order, Finset.sum_map_toList]
  funext x
  rw [Finset.sum_apply]
  exact h x

end Critical.Low
