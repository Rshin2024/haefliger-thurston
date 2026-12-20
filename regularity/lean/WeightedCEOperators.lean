import WeightedCETable

/-!
# A finite loss for every fixed operator

The filtration on the external module tracks a lower exponent r and a
distinguished exponent at least r+w. The scalar action is by the opposite
ring. The loss property is closed under ring operations. It suffices
to check it on any generating family, at each fixed supported degree.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section

variable {R : Type} [Ring R] {T : ℤ → Type}
    [∀ b, AddCommGroup (T b)] [∀ b, Module Rᵐᵒᵖ (T b)] [∀ b, Module ℚ (T b)]

structure Tracks (R : Type) [Ring R] (T : ℤ → Type)
    [∀ b, AddCommGroup (T b)] [∀ b, Module Rᵐᵒᵖ (T b)] [∀ b, Module ℚ (T b)] where
  Y : ∀ b, ℤ → ℤ → Submodule ℚ (T b)
  mono : ∀ b w, Antitone (fun r => Y b r w)

namespace Tracks
variable (A : Tracks R T) {c d : R} {k l : ℤ}

def Cost (c : R) (k : ℤ) : Prop :=
  ∀ b : ℤ, 1 ≤ b → ∀ r : ℤ, (k+1)*b ≤ r → ∀ w : ℤ, 0 ≤ w →
    ∀ y ∈ A.Y b r w, MulOpposite.op c • y ∈ A.Y b (r-k*b) w

def Bounded (c : R) := ∃ k : ℤ, 0 ≤ k ∧ A.Cost c k

variable {A}

lemma Cost.weaken (h : A.Cost c k) (le : k ≤ l) : A.Cost c l := by
  intro b hb r hr w hw y hy
  have e := mul_le_mul_of_nonneg_right le (by omega : 0 ≤ b)
  rw [add_mul,one_mul] at hr
  exact A.mono b w (by omega : r-l*b ≤ r-k*b)
    (h b hb r (by rw [add_mul,one_mul]; omega) w hw y hy)

lemma Cost.add (hc : A.Cost c k) (hd : A.Cost d k) : A.Cost (c+d) k := by
  intro b hb r hr w hw y hy
  rw [MulOpposite.op_add,add_smul]
  exact Submodule.add_mem _ (hc _ hb _ hr _ hw _ hy) (hd _ hb _ hr _ hw _ hy)

lemma Cost.neg (hc : A.Cost c k) : A.Cost (-c) k := by
  intro b hb r hr w hw y hy
  rw [MulOpposite.op_neg,neg_smul]
  exact Submodule.neg_mem _ (hc _ hb _ hr _ hw _ hy)

lemma Cost.mul (hc : A.Cost c k) (hd : A.Cost d l) (hl : 0 ≤ l) : A.Cost (c*d) (k+l) := by
  intro b hb r hr w hw y hy
  have b0 : 0 ≤ b := by omega
  have l0 := mul_nonneg hl b0
  rw [add_mul,add_mul,one_mul] at hr
  have e := hc b hb r (by rw [add_mul,one_mul]; omega) w hw y hy
  have z := hd b hb (r-k*b) (by rw [add_mul,one_mul]; omega) w hw _ e
  rw [MulOpposite.op_mul,mul_smul,add_mul,← sub_sub]
  exact z

def algebra (A : Tracks R T) : Subring R where
  carrier := {c | A.Bounded c}
  zero_mem' := ⟨0,le_rfl,by intro b hb r hr w hw y hy; simp⟩
  one_mem' := ⟨0,le_rfl,by intro b hb r hr w hw y hy; simpa using hy⟩
  add_mem' := by
    rintro c d ⟨k,hk,h⟩ ⟨l,hl,g⟩
    exact ⟨max k l,by omega,(h.weaken (le_max_left _ _)).add (g.weaken (le_max_right _ _))⟩
  neg_mem' := by
    rintro c ⟨k,hk,h⟩
    exact ⟨k,hk,h.neg⟩
  mul_mem' := by
    rintro c d ⟨k,hk,h⟩ ⟨l,hl,g⟩
    exact ⟨k+l,by omega,h.mul g hl⟩

theorem of_generators (A : Tracks R T) (s : Set R) (gen : Subring.closure s = ⊤)
    (test : ∀ c ∈ s, A.Bounded c) : ∀ c, A.Bounded c := by
  have x : Subring.closure s ≤ A.algebra := Subring.closure_le.mpr (fun c hc => test c hc)
  rw [gen] at x
  exact fun c => x (Subring.mem_top c)

end Tracks

namespace Bal
variable {A B : Type} [AddCommGroup A] [Module ℚ A] [Module R A]
    [AddCommGroup B] [Module ℚ B] [Module Rᵐᵒᵖ B]

def leftPair (R : Type) [Ring R] [Module R A] [Module Rᵐᵒᵖ B] (y : B) :
    A →ₗ[ℚ] Bal R A B where
  toFun x := Bal.pair R x y
  map_add' := by intros; rw [pair_add]
  map_smul' := by intros; simp only [pair,← TensorProduct.smul_tmul',map_smul,RingHom.id_apply]

lemma pair_sum (R : Type) [Ring R] [Module R A] [Module Rᵐᵒᵖ B] {ι : Type} (s : Finset ι)
    (f : ι → A) (y : B) : Bal.pair R (∑ i ∈ s, f i) y = ∑ i ∈ s, Bal.pair R (f i) y :=
  map_sum (leftPair R y) f s

end Bal
end
end HaefligerThurston.WeightedCE
