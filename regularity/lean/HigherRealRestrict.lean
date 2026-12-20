import HigherRealPivot

/-! Restrict the full polynomial current to the lower block by zero
extension of matrices. The upper variables become inert scalars.
The disappearing lower variables form an invariant family. -/

noncomputable section
namespace HaefligerThurston.HigherReal
open Matrix MvPolynomial HaefligerThurston.Rank

variable {R J S : Type} [DecidableEq R] [CommRing S]
    {r i k : ℕ} (q : Pivot R J r)

def extendMatrix (M : Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ) : Matrix R R ℝ :=
  of fun a b => if ha : ∀ x, q.row x ≠ a then
    if hb : ∀ y, q.row y ≠ b then M ⟨a,ha⟩ ⟨b,hb⟩ else 0 else 0

lemma extend_upper_left (M : Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ) (a : Fin r) (b : R) :
    extendMatrix q M (q.row a) b = 0 := by simp [extendMatrix]

lemma extend_upper_right (M : Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ) (a : R) (b : Fin r) :
    extendMatrix q M a (q.row b) = 0 := by simp [extendMatrix]

lemma extend_lower (M : Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ) (a b : Weyl.Lower q) :
    extendMatrix q M a.val b.val = M a b := by simp [extendMatrix,a.property,b.property]

lemma row_cases (t : R) : (∃ a, t = q.row a) ∨ (∃ a : Weyl.Lower q, t = a.val) := by
  by_cases h : ∀ a, q.row a ≠ t
  · exact Or.inr ⟨⟨t,h⟩,rfl⟩
  · push Not at h
    obtain ⟨a,rfl⟩ := h
    exact Or.inl ⟨a,rfl⟩

lemma extend_frame {L U : Type} [DecidableEq U] (std : L → Bool) (owner : L → Option U)
    (j : Option U) (l : L) (M : Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ) :
    matrices std owner j (extendMatrix q M) l =
      extendMatrix q (matrices std owner j M l) := by
  ext a b
  rcases row_cases q a with ⟨a,rfl⟩|⟨a,rfl⟩ <;>
    rcases row_cases q b with ⟨b,rfl⟩|⟨b,rfl⟩ <;>
    by_cases h : owner l = j <;> cases e : std l <;>
    simp [matrices,frame,h,e,extend_upper_left,extend_upper_right,extend_lower]

omit [DecidableEq R] in
lemma up_shape (l : Weyl.Labels q i k) :
    (fullShape J i k).std (up q l) = (Weyl.shape q i k).std l ∧
    (fullShape J i k).owner (up q l) = (Weyl.shape q i k).owner l := by
  rcases l with ((b|j)|(t|j)) <;> exact ⟨rfl,rfl⟩

variable [Fintype R]

lemma extend_trace (M : Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ) :
    (extendMatrix q M).trace = M.trace := by
  simp only [Matrix.trace,Matrix.diag_apply]
  rw [←split_columns q.row]
  simp only [extend_upper_left,extend_lower,Finset.sum_const_zero,zero_add]

variable [Algebra ℝ S]

lemma variable_upper (Z : FullLabel J i k → Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ)
    (l : FullLabel J i k) (a : Fin r) :
    (variableAction (fun t => extendMatrix q (Z t)) (l,q.row a) : Full R J S i k) = 0 := by
  simp [variableAction,extend_upper_right]

lemma variable_lower (Z : FullLabel J i k → Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ)
    (l : FullLabel J i k) (a : Weyl.Lower q) :
    (variableAction (fun t => extendMatrix q (Z t)) (l,a.val) : Full R J S i k) =
      ∑ b : Weyl.Lower q, algebraMap ℝ (Full R J S i k) (Z l b a) * X (l,b.val) := by
  unfold variableAction
  rw [←split_columns q.row]
  simp only [extend_upper_left,extend_lower,map_zero,zero_mul,Finset.sum_const_zero,zero_add]

abbrev fullMatrices (j : Option (Fin i)) (M : Matrix R R ℝ) :=
  matrices (fullShape J i k).std (fullShape J i k).owner j M

abbrev smallMatrices (j : Option (Fin i)) (M : Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ) :=
  matrices (Weyl.shape q i k).std (Weyl.shape q i k).owner j M

variable [DecidableEq J]

lemma project_X (j : Option (Fin i)) (M : Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ)
    (x : FullLabel J i k × R) :
    project q (derive (fullMatrices j (extendMatrix q M)) (X x : Full R J S i k)) =
      derive (smallMatrices q j M) (project q (X x : Full R J S i k)) := by
  obtain ⟨l,t⟩ := x
  have he : fullMatrices (J:=J) (k:=k) j (extendMatrix q M) =
      fun l => extendMatrix q (fullMatrices (J:=J) (k:=k) j M l) :=
    funext fun _ => extend_frame _ _ _ _ _ _
  unfold derive
  rw [he,mkDerivation_X]
  rcases row_cases q t with ⟨a,rfl⟩|⟨a,rfl⟩
  · rw [variable_upper,map_zero,project_upper,derivation_C]
  rw [variable_lower,map_sum]
  rcases label_cases q l with ⟨b,rfl⟩|⟨d,rfl⟩
  · simp only [map_mul,project_corner,mul_zero,Finset.sum_const_zero,map_zero]
  · rw [project_lower,mkDerivation_X]
    unfold variableAction
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_mul,project_real,project_lower]
    simp only [fullMatrices,smallMatrices,matrices,(up_shape q d).1,(up_shape q d).2]

lemma project_derive (j : Option (Fin i)) (M : Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ)
    (f : Full R J S i k) :
    project q (derive (fullMatrices j (extendMatrix q M)) f) =
      derive (smallMatrices q j M) (project q f) := by
  induction f using MvPolynomial.induction_on with
  | C t => rw [derivation_C,map_zero,project_C,derivation_C]
  | add f g hf hg => rw [map_add,map_add,hf,hg,map_add,map_add]
  | mul_X f x hf =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,hf,
      project_X,map_mul,Derivation.leibniz,smul_eq_mul,smul_eq_mul]


lemma project_slot (j : Option (Fin i)) (M : Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ)
    (f : Full R J S i k) :
    project q (polynomialSlot (fullShape J i k).std (fullShape J i k).owner
        j (extendMatrix q M) f) =
      polynomialSlot (Weyl.shape q i k).std (Weyl.shape q i k).owner j M (project q f) := by
  change project q (derive (fullMatrices j (extendMatrix q M)) f -
    algebraMap ℝ S (if none = j then (extendMatrix q M).trace else 0) • f) =
    derive (smallMatrices q j M) (project q f) -
    algebraMap ℝ (Full R J S i k) (if none = j then M.trace else 0) • project q f
  rw [map_sub,project_derive,extend_trace,←C_mul',map_mul,project_C,←C_mul']
  rw [IsScalarTower.algebraMap_apply ℝ S (Full R J S i k)]
  rfl

lemma project_current (z : Fin i → S) (M : Matrix (Weyl.Lower q) (Weyl.Lower q) ℝ)
    (e : ℕ) (f : Full R J S i k) :
    project q (polynomialCurrent (fullShape J i k).std (fullShape J i k).owner z
        (extendMatrix q M) e f) =
      polynomialCurrent (Weyl.shape q i k).std (Weyl.shape q i k).owner (C ∘ z)
        M e (project q f) := by
  simp only [polynomialCurrent,LinearMap.sum_apply,LinearMap.smul_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hp : (C (Profile.parameter z j) : Full R J S i k) = Profile.parameter (C ∘ z) j := by
    cases j <;> simp [Profile.parameter]
  rw [←C_mul',map_mul,project_C,project_slot,map_pow,hp,C_mul']

end HaefligerThurston.HigherReal
