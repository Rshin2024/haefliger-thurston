import FiniteCritical.HurMarked
import FiniteCritical.HurTrace

/-! Additivity of the boundary value in homotopy. -/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval
variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}
variable {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}

abbrev Faces (k n : ℕ) (x : X) := Fin (k+2) → Marked k n x

def value (a : Faces k n x) : GroupAt k n x := cls (traceMap a)
def single (i : Fin (k+2)) (a : Marked k n x) : Faces k n x :=
  fun j => if j = i then a else still k n x

lemma value_congr {a b : Faces k n x} (he : ∀ i, cls (a i) = cls (b i)) :
    value a = value b :=
  cls_eq.mpr (trace_rel (f:=fun i => (a i).val) (g:=fun i => (b i).val)
    (fun i => (a i).property) (fun i => (b i).property) (fun i => cls_eq.mp (he i)))

lemma value_first (a : Marked k n x) : value (single 0 a) = cls a := by
  apply cls_eq.mpr
  exact trace_single (f:=fun i => (single 0 a i).val)
    (fun i => (single 0 a i).property) (by simp [single])
    (by intro i hi; simp [single,hi,still])

variable [NeZero n]

lemma value_add {a b c : Faces k n x} (he : ∀ i, cls (a i) = cls (b i) + cls (c i)) :
    value a = value b + value c := by
  have hd : value a = value (fun i => combine (b i) (c i)) := by
    apply value_congr
    intro i
    rw [he,cls_combine]
  rw [hd]
  unfold value
  rw [combine_trace,cls_combine]

lemma value_zero : value (fun _ => still k n x) = 0 := by
  have he : value (fun _ => still k n x) = value (single 0 (still k n x)) := by
    apply value_congr
    simp [single]
  rw [he,value_first,cls_still]

lemma value_extends (hk : 0 < k) (a : Faces k n x) (g : C(S (k+1),Loops n x))
    (he : ∀ i, face i g = (a i).val) : value a = 0 := by
  rw [←cls_still (k:=k) (n:=n) (x:=x)]
  exact cls_eq.mpr (trace_fill hk (f:=fun i => (a i).val)
    (fun i => (a i).property) g he)

variable [NeZero k]

lemma value_sum (a : Faces k n x) : value a = ∑ i, value (single i (a i)) := by
  let part := fun (s : Finset (Fin (k+2))) (i : Fin (k+2)) =>
    if i ∈ s then a i else still k n x
  have claim (s : Finset (Fin (k+2))) :
      value (part s) = ∑ i ∈ s, value (single i (a i)) := by
    induction s using Finset.induction_on with
    | empty => simpa [part] using value_zero (k:=k) (n:=n) (x:=x)
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi,←ih]
      apply value_add
      intro j
      by_cases hj : j = i
      · subst j
        simp [part,single,hi]
      simp [part,single,hj]
  simpa [part] using claim Finset.univ

end FiniteOrderTools.Hur
