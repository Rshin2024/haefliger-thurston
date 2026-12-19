import PrefixJetCentral
/-!
# The compensating section over a central truncation

For a pair of actual nominal group elements, use the first as the anchor.
The total evaluated fields agree exactly after lifting. The section need
not commute with deleting the anchor or with multiplication.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Graded.Stage
open Smooth Polynomial Finset Torus
open scoped Topology ContDiff
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n N : ℕ}
  {t h R : ℝ}

def field (t : ℝ) (x : Stage ι H n) : Torus.Field ι := total t (n+2) x.jet

omit [DecidableEq ι] in
lemma regular (t : ℝ) (x : Stage ι H n) : Regular (field t x) :=
  total_regular t fun _ _ => x.valid.regular _

omit [DecidableEq ι] in
lemma cube (t : ℝ) (x : Stage ι H n) : Cube (((n+2:ℕ):ℝ)*H.val) (field t x) := by
  refine ⟨regular t x,fun i k hk => ?_⟩
  rw [field,total_modes t (fun _ _ => x.valid.regular _)]
  apply Finset.sum_eq_zero;intro a ha
  have h : (a:ℝ)*H.val < ‖k‖ :=
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_Ico.mp ha).2.le)
      (zero_le_one.trans H.property)).trans_lt hk
  rw [table,(x.valid.layer a ha).vanish i k h,smul_zero]

def difference (t : ℝ) (x₀ x : Stage ι H n) : Torus.Field ι :=
  (t^(n+2))⁻¹ • (field t x₀-field t x)

def corrected (t : ℝ) (x₀ x : Stage ι H n) : Stage ι H (n+1) where
  jet a := if a=n+2 then difference t x₀ x else x.jet a
  valid := by
    constructor
    · intro a ha
      split
      next e =>
        subst a
        exact Taylor.scalar_cube ((cube t x₀).sub (cube t x)) _
      next e =>
        rw [mem_Ico] at ha
        exact x.valid.layer a (mem_Ico.mpr (by omega))
    · intro a ha
      rw [mem_Ico] at ha
      rw [ite_eq_right (by omega)]
      exact x.valid.outside _ (mem_Ico.not.mpr (by omega))

omit [DecidableEq ι] in
lemma corrected_in (t : ℝ) (x₀ x : Stage ι H n) (a : ℕ) (ha : a ∈ Ico 1 (n+2)) :
    (corrected t x₀ x).jet a = x.jet a := ite_eq_right (mem_Ico.mp ha).2.ne

lemma lower_corrected (t : ℝ) (x₀ x : Stage ι H n) :
    lower H ι (Nat.le_succ n) (corrected t x₀ x) = x := by
  apply detect;apply code_equal
  intro a ha;rw [lower_in _ _ _ ha,corrected_in _ _ _ _ ha]

omit [DecidableEq ι] in
lemma anchor (t : ℝ) (x : Stage ι H n) : corrected t x x = pad (Nat.le_succ n) x := by
  apply ext;funext a
  change (if a=n+2 then difference t x x else x.jet a) = x.jet a
  split
  next e =>
    subst a
    rw [difference,sub_self,smul_zero,x.valid.outside (n+2) (by simp)]
  · rfl

omit [DecidableEq ι] in
theorem agreement (ht : 0<t) (x₀ x : Stage ι H n) :
    field t (corrected t x₀ x) = field t x₀ := by
  have e : (∑ a ∈ Ico 1 (n+2), t^a • (corrected t x₀ x).jet a) = field t x := by
    unfold field total;apply Finset.sum_congr rfl;intro a ha;rw [corrected_in t x₀ x a ha]
  rw [field,total,sum_Ico_succ_top (show 1 ≤ n+2 by omega),e,
    show (corrected t x₀ x).jet (n+2) = difference t x₀ x from ite_eq_left rfl,
    difference,smul_inv_smul₀ (pow_pos ht _).ne',add_sub_cancel]

omit [DecidableEq ι] in
lemma corrected_table (t : ℝ) (x₀ x : Stage ι H n) (i : ι) :
    table (corrected t x₀ x).jet i = Witness.sectionAt t (n+2) (table x₀.jet i) (table x.jet i) := by
  funext a k
  by_cases e : a = n+2
  · subst a
    rw [table,show (corrected t x₀ x).jet (n+2) = difference t x₀ x from ite_eq_left rfl,
      difference,modes_scale,modes_sub (regular t x₀).smooth.continuous (regular t x).smooth.continuous,
      field,field,total_modes t (fun _ _ => x₀.valid.regular _),total_modes t (fun _ _ => x.valid.regular _),
      Witness.sectionAt,ite_eq_left rfl,Witness.compensate]
  · rw [table,show (corrected t x₀ x).jet a = x.jet a from ite_eq_right e,
      Witness.sectionAt,ite_eq_right e];rfl

def Bound (N : ℕ) (t h R : ℝ) (x : Stage ι H n) :=
  ∀ i, Witness.Fits t H.val h R N (n+2) (table x.jet i)

theorem section_bound (ht : 0<t) (hr : 0≤R) (hh : 0≤h) (hn : n+2 ≤ N)
    {x₀ x : Stage ι H n} (u : Bound N t h R x₀) (v : Bound N t h R x)
    (he : Near (t^(n+2)*R) (field t x₀) (field t x)) :
    Bound N t h ((1+2*((n+2:ℕ):ℝ))*R) (corrected t x₀ x) := by
  intro i
  rw [corrected_table]
  apply Witness.section_fit ht hr (zero_le_one.trans H.property) hh hn (u i) (v i)
  intro k
  have e := modes_bound he.small i k
  rw [modes_sub (regular t x₀).smooth.continuous (regular t x).smooth.continuous,field,field,
    total_modes t (fun _ _ => x₀.valid.regular _),total_modes t (fun _ _ => x.valid.regular _)] at e
  exact e

def Fixed (v : Space ι) (x : Stage ι H n) := ∀ a ∈ Ico 1 (n+2), Torus.Invariant v (x.jet a)

omit [DecidableEq ι] in
lemma field_fixed {v : Space ι} {x : Stage ι H n} (hx : Fixed v x) (t : ℝ) :
    Torus.Invariant v (field t x) := by
  intro y
  rw [field,total,Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun a ha => by rw [Pi.smul_apply,Pi.smul_apply,hx a ha y]

omit [DecidableEq ι] in
lemma corrected_fixed {v : Space ι} {x₀ x : Stage ι H n} (u : Fixed v x₀) (w : Fixed v x)
    (t : ℝ) : Fixed v (corrected t x₀ x) := by
  intro a ha y
  by_cases h : a=n+2
  · subst a
    rw [show (corrected t x₀ x).jet (n+2) = difference t x₀ x from ite_eq_left rfl,
      difference,Pi.smul_apply,Pi.smul_apply,Pi.sub_apply,Pi.sub_apply,field_fixed u t y,field_fixed w t y]
  · have ha' : a ∈ Ico 1 (n+2) := by rw [mem_Ico] at ha ⊢;omega
    rw [corrected_in t x₀ x a ha',w a ha' y]

end HaefligerThurston.Prefix.Graded.Stage
