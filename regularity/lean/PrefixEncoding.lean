import PrefixFormalField
/-!
# Actual reconstruction from nominal shells

Every grade is a real, smooth periodic field. The total field recovered
from a cubic input is exactly that input. The operation preserves each
translation symmetry, including those not coming from real subspaces.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Torus
open MeasureTheory Smooth Phase Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {t H h R B : ℝ} {N a : ℕ} {F G : Field ι}
  {X : Jet ι} {v : Space ι}

def shell (t H : ℝ) (F : Field ι) (a : ℕ) : Table ι :=
  fun i => Witness.assign t H (modes F i) a

def encode (t H : ℝ) (N : ℕ) (F : Field ι) : Jet ι := fun a =>
  if a ∈ Ico 1 N then synth (a*H) (shell t H F a) else 0

omit [DecidableEq ι] in
lemma shell_real (t H : ℝ) (F : Field ι) (a : ℕ) : RealTable (shell t H F a) := by
  intro i k
  have he : Witness.Band H a (-k) ↔ Witness.Band H a k := by simp [Witness.Band]
  simp only [shell,Witness.assign]
  by_cases e : Witness.Band H a k
  · rw [ite_eq_left e,ite_eq_left (he.mpr e),Complex.real_smul,map_mul,Complex.conj_ofReal,
      modes_real F i k,Complex.real_smul]
  · rw [ite_eq_right e,ite_eq_right (mt he.mp e),map_zero]

lemma encode_regular (t H : ℝ) (N : ℕ) (F : Field ι) (a : ℕ) :
    Regular (encode t H N F a) := by
  rw [encode]
  split
  · exact synth_regular _ _
  · exact Regular.zero ι

lemma encode_modes (t : ℝ) (hH : 0 ≤ H) (ha : a ∈ Ico 1 N)
    (F : Field ι) (i : ι) (k : ι → ℤ) :
    modes (encode t H N F a) i k = Witness.assign t H (modes F i) a k := by
  rw [encode,ite_eq_left ha,modes_synth (shell_real t H F a)]
  split
  · rfl
  · rename_i hk
    rw [Witness.assign,ite_eq_right (fun e => hk ((box_iff (by positivity)).mpr e.1))]

lemma encode_total (ht : 0<t) (hH : 0≤H) (hN : 2≤N) (hf : Cube (nominal H N) F) :
    total t N (encode t H N F) = F := by
  have hr (a) (_ : a ∈ Ico 1 N) := encode_regular t H N F a
  apply (total_regular t hr).ext hf.toRegular
  intro i k
  rw [total_modes t hr]
  have e : Witness.body t N (table (encode t H N F) i) k =
      Witness.body t N (Witness.assign t H (modes F i)) k := by
    apply Finset.sum_congr rfl
    intro a ha
    rw [table,encode_modes t hH ha]
  rw [e]
  by_cases hk : ‖k‖ ≤ nominal H N
  · exact Witness.body_assign ht hN hH hk
  · have hz := hf.vanish i k (lt_of_not_ge hk)
    rw [hz]
    apply Finset.sum_eq_zero;intro a _
    rw [Witness.assign]
    split <;> simp [hz]

lemma encode_shift (t : ℝ) (hH : 0 ≤ H) (N : ℕ) (hf : Regular F)
    (h : Invariant v F) (a : ℕ) : Invariant v (encode t H N F a) := by
  by_cases ha : a ∈ Ico 1 N
  · apply invariant_of_modes (encode_regular t H N F a)
    intro i k
    rw [encode_modes t hH ha,Witness.assign]
    split
    · rw [mul_smul_comm,modes_invariant hf.per h]
    · rw [mul_zero]
  · rw [encode,ite_eq_right ha];exact fun _ => rfl

lemma encode_zero (t : ℝ) (hH : 0 ≤ H) (N : ℕ) :
    encode t H N (0:Field ι) = 0 := by
  funext a
  by_cases ha : a ∈ Ico 1 N
  · apply (encode_regular ..).ext (Regular.zero ι)
    intro i k
    rw [encode_modes t hH ha,Witness.assign,modes_zero]
    split <;> simp
  · rw [encode,ite_eq_right ha];rfl

lemma encode_close (ht : 0<t) (hH : 0≤H) (hr : 0≤R) (ha : a ∈ Ico 1 N)
    (hf : Continuous F) (hg : Continuous G) (he : Near (t^N*R) F G)
    (i : ι) (k : ι → ℤ) :
    ‖modes (encode t H N F a) i k - modes (encode t H N G a) i k‖ ≤ t^(N-a)*R := by
  rw [encode_modes t hH ha,encode_modes t hH ha]
  apply Witness.assign_close ht hr (mem_Ico.mp ha).2.le
  intro j
  rw [←modes_sub hf hg]
  exact modes_bound he.small i j

lemma encode_effective (ht : 0<t) (hu : t≤1) (hH : 0≤H) (hh : 0≤h) (hr : 0≤R)
    (hb : 0 ≤ B) (hf : Continuous F) (u : Effective t H h R N X)
    (he : Near (t^N*B) F (total t N X)) :
    Effective t H (min H (N*h)) (B+N*R) N (encode t H N F) := by
  refine ⟨fun a _ => encode_regular _ _ _ _ a,fun i a ha => ?_⟩
  have e (k : ι → ℤ) : ‖modes F i k - Witness.body t N (table X i) k‖ ≤ t^N*B := by
    rw [←total_modes t u.regular,←modes_sub hf (total_regular t u.regular).smooth.continuous]
    exact modes_bound he.small i k
  have h₀ : table (encode t H N F) i a = Witness.assign t H (modes F i) a :=
    funext (encode_modes t hH ha F i)
  rw [h₀]
  exact Witness.assign_bound ht hu hr hb hH hh (u.fits i) e a ha

end HaefligerThurston.Prefix.Torus
