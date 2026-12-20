import FiniteDirect.AboveValue

/-!
# Universal singular cocycle in the first possible degree at least two

Repeated adjacent faces determine the signs. Coherent straightening of
the lower-dimensional simplices lets the cocycle read off the relative
homotopy class of every based simplex.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Hur Prism
open scoped Topology unitInterval
variable {k : ℕ} [NeZero k] {Y : Type} [TopologicalSpace Y] {y : Y}

lemma value_extends (a : Table k y) (s : Indices k) (g : C(S (k+1),Y))
    (e : ∀ i, face i g = (mask a s i).val) : value a s = 0 := by
  have h := trace_fill (Nat.pos_of_ne_zero (NeZero.ne k))
    (f:=fun i => (mask a s i).val) (fun i => (mask a s i).property) g e
  have he := (Sticks.homotopic_iff (trace_based (f:=fun i => (mask a s i).val)
    (fun i => (mask a s i).property)) (blank k y).property).mpr h
  exact same_record.mpr he

def spot (i : Fin (k+2)) (a : Mark k y) : GroupAt k y := value (fun _ => a) {i}

omit [NeZero k] in
lemma spot_first (a : Mark k y) : spot 0 a = cls a := by
  exact same_record.mpr ((Sticks.homotopic_iff _ _).mpr
    (trace_single (f:=fun i => (mask (fun _ => a) {0} i).val)
      (fun i => (mask (fun _ => a) {0} i).property)
      (by simp [mask]) (by intro i hi; simp [mask,hi,blank])))

variable [Nontrivial (Fin k)]

lemma spot_next (a : Mark k y) (i : Fin (k+1)) : spot i.succ a = -spot i.castSucc a := by
  obtain ⟨g,hg⟩ := adjacent i a.property
  have he : value (fun _ => a) {i.succ,i.castSucc} = 0 := by
    refine value_extends _ _ g ?_
    intro j
    rw [hg]
    simp only [mask,Finset.mem_insert,Finset.mem_singleton,or_comm]
    split <;> rfl
  have hne : i.succ ≠ i.castSucc := Fin.castSucc_lt_succ.ne'
  rw [value_sum,Finset.sum_pair hne] at he
  exact eq_neg_of_add_eq_zero_left he

lemma spot_position (a : Mark k y) (i : Fin (k+2)) :
    spot i a = (-1 : ℤ)^i.val • cls a := by
  induction i using Fin.induction with
  | zero => simp [spot_first]
  | succ i ih => rw [spot_next,ih,Fin.val_succ,Fin.val_castSucc,pow_succ,mul_neg_one,neg_smul]

lemma zero_boundary (a : Table k y) (g : C(S (k+1),Y)) (e : ∀ i, face i g = (a i).val) :
    ∑ i : Fin (k+2), (-1 : ℤ)^i.val • cls (a i) = 0 := by
  have h := value_extends a Finset.univ g (by intro i; simp [mask,e])
  have term (i : Fin (k+2)) : value a {i} = (-1 : ℤ)^i.val • cls (a i) := by
    rw [← spot_position]
    apply value_eq
    intro j
    by_cases hj : j = i
    · subst j
      rfl
    simp [mask,hj]
  simpa only [value_sum a Finset.univ,term] using h

end FiniteOrderTools.FiniteGerms.Above
