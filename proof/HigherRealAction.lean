import RankNoFractions

/-!
# Ordinary tensor factors for the bottom block

One position is a single standard or dual vector. Distinct positions may
belong to the same symmetric column. We first work in the whole array
space. The symmetric subspace will be cut out by products of evaluations.
-/

noncomputable section
namespace HaefligerThurston.HigherReal
open Matrix
open scoped Matrix

variable {A D L : Type} [DecidableEq A] [Fintype A] [Fintype D] [DecidableEq D]

/-- Matrix acting in just one tensor position. -/
def atPos (a : A) :
    Matrix D D ℝ →ₗ[ℝ] Matrix (A → D) (A → D) ℝ where
  toFun X := of fun i j =>
    if ∀ b, b ≠ a → i b = j b then X (i a) (j a) else 0
  map_add' X Y := by
    ext i j
    simp only [of_apply,Matrix.add_apply]
    split <;> simp
  map_smul' t X := by
    ext i j
    simp only [of_apply,Matrix.smul_apply,RingHom.id_apply]
    split <;> simp

omit [Fintype D] in
lemma pos_transpose (a : A) (X : Matrix D D ℝ) :
    atPos a Xᵀ = (atPos a X)ᵀ := by
  ext i j
  simp only [atPos,LinearMap.coe_mk,AddHom.coe_mk,of_apply,transpose_apply]
  simp only [show (∀ b, b ≠ a → i b = j b) ↔ (∀ b, b ≠ a → j b = i b) from
    ⟨fun h b hb => (h b hb).symm,fun h b hb => (h b hb).symm⟩]

lemma pos_apply (a : A) (X : Matrix D D ℝ) (v : (A → D) → ℝ) (i : A → D) :
    (atPos a X *ᵥ v) i = ∑ k, X (i a) k * v (Function.update i a k) := by
  change ∑ j, (if ∀ b, b ≠ a → i b = j b then X (i a) (j a) else 0) * v j = _
  simp only [ite_mul,zero_mul,←Finset.sum_filter]
  refine Finset.sum_bij' (fun j _ => j a) (fun k _ => Function.update i a k)
    (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ ?_
  · intro k _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun b hb => by simp [hb]⟩
  · intro j hj
    funext b
    by_cases hb : b = a
    · subst b;exact Function.update_self _ _ _
    · simpa [hb] using (Finset.mem_filter.mp hj).2 b hb
  · intro k _
    exact Function.update_self _ _ _
  · intro j hj
    have eq : Function.update i a (j a) = j := by
      funext b
      by_cases hb : b = a
      · subst b;exact Function.update_self _ _ _
      · simpa [hb] using (Finset.mem_filter.mp hj).2 b hb
    rw [eq]

lemma pos_mul (a : A) (X Y : Matrix D D ℝ) :
    atPos a (X*Y) = atPos a X * atPos a Y := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [←mulVec_mulVec]
  funext i
  simp only [pos_apply,Matrix.mul_apply,Finset.sum_mul,Finset.mul_sum,
    Function.update_self,Function.update_idem,mul_assoc]
  rw [Finset.sum_comm]

lemma pos_one (a : A) : atPos (D:=D) a 1 = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [one_mulVec]
  funext i
  simp [pos_apply,Matrix.one_apply,ite_mul]

lemma pos_commute {a b : A} (h : a ≠ b) (X Y : Matrix D D ℝ) :
    Commute (atPos a X) (atPos b Y) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [←mulVec_mulVec,←mulVec_mulVec]
  funext i
  simp only [pos_apply,Finset.mul_sum,Function.update_comm h,Function.update_of_ne h,
    Function.update_of_ne h.symm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

/-- Sum of infinitesimal actions, one common matrix per column. -/
def tensor (col : A → L) :
    (L → Matrix D D ℝ) →ₗ[ℝ] Matrix (A → D) (A → D) ℝ where
  toFun X := ∑ a, atPos a (X (col a))
  map_add' X Y := by simp [Finset.sum_add_distrib]
  map_smul' t X := by simp [Finset.smul_sum]

omit [Fintype D] in
lemma tensor_transpose (col : A → L) (X : L → Matrix D D ℝ) :
    tensor col (fun l => (X l)ᵀ) = (tensor col X)ᵀ := by
  simp only [tensor,LinearMap.coe_mk,AddHom.coe_mk,pos_transpose,transpose_sum]

lemma tensor_bracket (col : A → L) (X Y : L → Matrix D D ℝ) :
    tensor col (fun l => X l * Y l - Y l * X l) =
    tensor col X * tensor col Y - tensor col Y * tensor col X := by
  simp only [tensor,LinearMap.coe_mk,AddHom.coe_mk]
  rw [Finset.sum_mul,Finset.mul_sum (s:=Finset.univ) (a:=∑ a, atPos a (Y (col a))),
    ←Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum,Finset.sum_mul,←Finset.sum_sub_distrib,
    Finset.sum_eq_single a,map_sub,pos_mul,pos_mul]
  · intro b _ hb
    exact sub_eq_zero.mpr (pos_commute hb.symm _ _).eq
  · exact fun h => False.elim (h (Finset.mem_univ _))

/-- Standard action for true and contragredient action for false. -/
def frame (std : Bool) : Matrix D D ℝ →ₗ[ℝ] Matrix D D ℝ where
  toFun X := if std then X else -Xᵀ
  map_add' X Y := by cases std <;> simp [add_comm]
  map_smul' t X := by cases std <;> simp

omit [Fintype D] [DecidableEq D] in
lemma frame_transpose (std : Bool) (X : Matrix D D ℝ) : frame std Xᵀ = (frame std X)ᵀ := by
  cases std <;> simp [frame]

omit [DecidableEq D] in
lemma frame_lie (std : Bool) (X Y : Matrix D D ℝ) :
    frame std (X*Y-Y*X) = frame std X * frame std Y - frame std Y * frame std X := by
  cases std <;> simp [frame,transpose_mul]


variable {J : Type} [DecidableEq J]

/-- Position a belongs to column col a. Each column carries just one kind
of vector and has a unique owner. The anchor has owner none. -/
structure Profile (A L J : Type) where
  col : A → L
  std : L → Bool
  owner : L → Option J

namespace Profile
variable (p : Profile A L J)

def localFrame (s : Finset (Option J)) :
    Matrix D D ℝ →ₗ[ℝ] (L → Matrix D D ℝ) where
  toFun X l := if p.owner l ∈ s then frame (p.std l) X else 0
  map_add' X Y := by funext l;split <;> simp_all
  map_smul' t X := by funext l;split <;> simp_all

def raw (s : Finset (Option J)) :
    Matrix D D ℝ →ₗ[ℝ] Matrix (A → D) (A → D) ℝ :=
  (tensor p.col).comp (p.localFrame s)

def act (s : Finset (Option J)) :
    Matrix D D ℝ →ₗ[ℝ] Matrix (A → D) (A → D) ℝ :=
  p.raw s - if none ∈ s then (Matrix.traceLinearMap D ℝ ℝ).smulRight 1 else 0

lemma act_apply (s : Finset (Option J)) (X : Matrix D D ℝ) :
    p.act s X = p.raw s X - (if none ∈ s then X.trace else 0) • 1 := by
  by_cases h : none ∈ s <;> simp [act,h]

omit [Fintype D] in
lemma raw_transpose (s : Finset (Option J)) (X : Matrix D D ℝ) :
    p.raw s Xᵀ = (p.raw s X)ᵀ := by
  unfold raw
  rw [LinearMap.comp_apply,LinearMap.comp_apply,←tensor_transpose]
  congr 1
  funext l
  simp only [localFrame,LinearMap.coe_mk,AddHom.coe_mk]
  split <;> simp [frame_transpose]

lemma act_transpose (s : Finset (Option J)) (X : Matrix D D ℝ) :
    p.act s Xᵀ = (p.act s X)ᵀ := by
  simp only [act_apply,raw_transpose,trace_transpose,transpose_sub,transpose_smul,transpose_one]

lemma raw_lie (s : Finset (Option J)) (X Y : Matrix D D ℝ) :
    p.raw s (X*Y-Y*X) = p.raw s X * p.raw s Y - p.raw s Y * p.raw s X := by
  simp only [raw,LinearMap.comp_apply]
  rw [←tensor_bracket]
  congr 1
  funext l
  simp only [localFrame,LinearMap.coe_mk,AddHom.coe_mk]
  split <;> simp [frame_lie]

lemma act_bracket (s t : Finset (Option J)) (X Y : Matrix D D ℝ) :
    p.act s X * p.act t Y - p.act t Y * p.act s X =
    p.raw s X * p.raw t Y - p.raw t Y * p.raw s X := by
  simp only [act_apply,sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,mul_one,one_mul,smul_sub]
  rw [smul_comm]
  abel

lemma act_lie (s : Finset (Option J)) (X Y : Matrix D D ℝ) :
    p.act s (X*Y-Y*X) = p.act s X * p.act s Y - p.act s Y * p.act s X := by
  rw [act_bracket,act_apply,raw_lie,trace_sub,trace_mul_comm,sub_self]
  simp

lemma act_commute {s t : Finset (Option J)} (h : Disjoint s t) (X Y : Matrix D D ℝ) :
    Commute (p.act s X) (p.act t Y) := by
  apply sub_eq_zero.mp
  rw [act_bracket]
  simp only [raw,LinearMap.comp_apply]
  rw [←tensor_bracket]
  convert map_zero (tensor (D:=D) p.col) using 2
  funext l
  by_cases hs : p.owner l ∈ s
  · have ht := Finset.disjoint_left.mp h hs
    simp [localFrame,ht]
  · simp [localFrame,hs]

lemma act_union {s t : Finset (Option J)} (h : Disjoint s t) (X : Matrix D D ℝ) :
    p.act (s ∪ t) X = p.act s X + p.act t X := by
  have e : p.localFrame (s ∪ t) X = p.localFrame s X + p.localFrame t X := by
    funext l
    by_cases hs : p.owner l ∈ s
    · have ht := Finset.disjoint_left.mp h hs
      simp [localFrame,hs,ht]
    · simp [localFrame,hs]
  simp only [act_apply,raw,LinearMap.comp_apply,e,map_add]
  by_cases hs : none ∈ s
  · have ht := Finset.disjoint_left.mp h hs
    simp [hs,ht];abel
  · simp [hs];abel

lemma act_empty (X : Matrix D D ℝ) : p.act ∅ X = 0 := by
  have e := p.act_union (s:=∅) (t:=∅) (by simp) X
  rw [Finset.empty_union] at e
  exact add_left_cancel (e.symm.trans (add_zero _).symm)

end Profile
end HaefligerThurston.HigherReal
