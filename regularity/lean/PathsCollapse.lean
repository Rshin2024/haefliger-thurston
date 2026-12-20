import Assembly

/-!
# Vertical slices of a stationary height function

The horizontal objects can be arbitrary. The subgroup of arrays
allowed in each degree need not be a product of individual subgroups.
A restriction is therefore always to a whole slice of one height.
-/

noncomputable section
namespace HaefligerThurston.Paths.Collapse
open Refinement
open scoped Classical

variable {I M G : Type} [AddCommGroup M] [AddCommGroup G]
  {k n p : ℕ} (H : I → ℕ)

abbrev Slice (H : I → ℕ) (h : ℕ) := {d : I // H d=h}

def take (h : ℕ) : (I → M) →+ (Slice H h → M) where
  toFun f d := f d.val
  map_zero' := rfl
  map_add' _ _ := rfl

def put (h : ℕ) : (Slice H h → M) →+ (I → M) where
  toFun f d := if e : H d=h then f ⟨d,e⟩ else 0
  map_zero' := by funext d;simp
  map_add' _ _ := by funext d;simp;split <;> simp

lemma take_apply (h : ℕ) (f : I → M) (d : Slice H h) :
    take H h f d = f d.val := rfl

lemma put_at (h : ℕ) (f : Slice H h → M) {d : I} (e : H d=h) :
    put H h f d=f ⟨d,e⟩ := dite_eq_left e

lemma put_else (h : ℕ) (f : Slice H h → M) {d : I} (e : H d≠h) :
    put H h f d=0 := dite_eq_right e

@[simp] lemma take_put (h : ℕ) (f : Slice H h → M) :
    take H h (put H h f)=f := funext fun d => put_at H h f d.property

lemma take_other (h : ℕ) (f : Slice H h → M) (e : k≠h) :
    take H k (put H h f)=0 :=
  funext fun d => put_else H h f (fun t => e (d.property.symm.trans t))

def Below (h : ℕ) (x : I → M) := ∀ d, h<H d → x d=0

lemma below_put (h : ℕ) (f : Slice H h → M) : Below H h (put H h f) :=
  fun _ e => put_else H h f (ne_of_gt e)

lemma take_above {x : I → M} (h : Below H k x) (e : k<n) :
    take H n x=0 := funext fun d => h d.val (d.property.symm ▸ e)

lemma drop {x : I → M} (h : Below H (k+1) x) (e : take H (k+1) x=0) : Below H k x := by
  intro d hd
  rcases (show k+1≤H d from hd).eq_or_lt with w|w
  · exact congrFun e ⟨d,w.symm⟩
  exact h _ w

lemma below_sub {x y : I → M} (h : Below H k x) (e : Below H k y) : Below H k (x-y) :=
  fun d a => by rw [Pi.sub_apply,h d a,e d a,sub_zero]

lemma restore {x : I → M} (h : Below H 0 x) : put H 0 (take H 0 x)=x := by
  funext d
  by_cases e : H d=0
  · rw [put_at H _ _ e];rfl
  rw [put_else H _ _ e,h d (Nat.pos_of_ne_zero e)]

variable (V : ∀ h, Assembly.Complex (Slice H h → M))

def total (n : ℕ) : AddSubgroup (I → M) where
  carrier := {x | Below H n x ∧ ∀ r, take H r x ∈ (V r).chain (n-r)}
  zero_mem' := ⟨fun _ _ => rfl,fun _ => by rw [map_zero];exact AddSubgroup.zero_mem _⟩
  add_mem' := by
    rintro x y ⟨a,b⟩ ⟨c,d⟩
    exact ⟨fun i h => by rw [Pi.add_apply,a i h,c i h,zero_add],
      fun r => by rw [map_add];exact AddSubgroup.add_mem _ (b r) (d r)⟩
  neg_mem' := by
    rintro x ⟨a,b⟩
    exact ⟨fun i h => by rw [Pi.neg_apply,a i h,neg_zero],
      fun r => by rw [map_neg];exact AddSubgroup.neg_mem _ (b r)⟩

lemma total_iff {x : I → M} :
    x ∈ total H V n ↔ Below H n x ∧ ∀ r, take H r x ∈ (V r).chain (n-r) := Iff.rfl

lemma put_mem {x : Slice H k → M} (h : k≤n) (e : x ∈ (V k).chain (n-k)) :
    put H k x ∈ total H V n := by
  refine ⟨fun _ t => below_put H _ x _ (lt_of_le_of_lt h t),fun r => ?_⟩
  by_cases p : r=k
  · subst r;rw [take_put];exact e
  rw [take_other H _ _ p];exact AddSubgroup.zero_mem _

lemma slice_mem {x : I → M} (h : x ∈ total H V n) (k : ℕ) :
    put H k (take H k x) ∈ total H V n := by
  by_cases p : k≤n
  · exact put_mem H V p (h.2 k)
  rw [take_above H h.1 (lt_of_not_ge p),map_zero];exact AddSubgroup.zero_mem _

end HaefligerThurston.Paths.Collapse
