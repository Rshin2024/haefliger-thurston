import FiniteCritical.HurProduct
import FiniteCritical.HurBox
import FiniteCritical.HurSphere

/-! The class of a based simplex in an iterated loop space. -/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval
variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}
variable {n : ℕ} {X : Type} [TopologicalSpace X] {x : X}

abbrev Marked (k n : ℕ) (x : X) :=
  {f : C(S k,Loops n x) // Based (base n x) f}

def still (k n : ℕ) (x : X) : Marked k n x :=
  ⟨ContinuousMap.const _ (base n x),fun _ _ => rfl⟩

def cls (a : Marked k n x) : GroupAt k n x := classOf (loop a.property)

lemma cls_eq {a b : Marked k n x} : cls a = cls b ↔
    ∃ H : C(I × S k,Loops n x), (∀ t, H (0,t) = a.val t) ∧
      (∀ t, H (1,t) = b.val t) ∧ ∀ r t, Rim t → H (r,t) = base n x := by
  unfold cls
  rw [classOf_eq]
  refine ⟨relate a.property b.property,?_⟩
  rintro ⟨H,h₀,h₁,hb⟩
  refine ⟨{
    toFun := fun p => H (p.1,box k p.2)
    continuous_toFun := by fun_prop
    map_zero_left := fun u => h₀ (box k u)
    map_one_left := fun u => h₁ (box k u)
    prop' := ?_ }⟩
  intro r u hu
  exact (hb r _ (box_rim u hu)).trans (a.property _ (box_rim u hu)).symm

def traceMap (a : Fin (k+2) → Marked k n x) : Marked k n x :=
  ⟨_,trace_based (f:=fun i => (a i).val) fun i => (a i).property⟩

lemma trace_on (a : Fin (k+2) → Marked k n x) (t : S k) (i : Fin (k+2))
    (z : S k) (h : globe k t = insert i z) : (traceMap a).val t = (a i).val z :=
  trace_eval (f:=fun i => (a i).val) (fun i => (a i).property) t i z h

variable [NeZero n]

@[simp] lemma cls_still : cls (still k n x) = 0 := classOf_const

def addLoops (n : ℕ) [NeZero n] (x : X) :
    C(Loops n x × Loops n x,Loops n x) := ⟨_,join_cont⟩

def combine (a b : Marked k n x) : Marked k n x :=
  ⟨(addLoops n x).comp (a.val.prodMk b.val),
    fun t ht => by
      change join (a.val t) (b.val t) = _
      rw [a.property t ht,b.property t ht,join_base]⟩

lemma cls_combine (a b : Marked k n x) : cls (combine a b) = cls a + cls b :=
  classOf_join (fun _ => rfl)

lemma combine_trace (a b : Fin (k+2) → Marked k n x) :
    traceMap (fun i => combine (a i) (b i)) = combine (traceMap a) (traceMap b) := by
  apply Subtype.ext
  apply ContinuousMap.ext
  intro t
  obtain ⟨i,z,hz⟩ := rim_insert (globe_rim k t)
  rw [trace_on _ t i z hz.symm]
  change join _ _ = join ((traceMap a).val t) ((traceMap b).val t)
  rw [trace_on a t i z hz.symm,trace_on b t i z hz.symm]
  rfl

end FiniteOrderTools.Hur
