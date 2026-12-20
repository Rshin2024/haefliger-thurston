import FiniteDirect.Order
import FiniteDirect.ReadCutOrder
import FiniteDirect.ReadCutGerm

/-!
# Adjoining a block of repeated vertices to one framed simplex

The new block is indexed by p and each of its vertices selects an old
one. Propagate the frame at the first selected vertex by derivatives.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms.ReadCut
open scoped Topology unitInterval
open Hur (S)
variable {k l m n : ℕ}

abbrev Axes (n : ℕ) := FiniteGerms.GL (Model n)

def slots (p : IX m → IX k) : IX (dim k m) → IX k :=
  Fin.append (m:=k+1) (n:=m+1) id p

omit [FiniteDirect.Regularity] in
@[simp] lemma slots_head (p : IX m → IX k) (i : IX k) :
    slots p (head m i) = i := by simp [slots,head]

omit [FiniteDirect.Regularity] in
@[simp] lemma slots_tail (p : IX m → IX k) (j : IX m) :
    slots p (tail k j) = p j := by simp [slots,tail]

omit [FiniteDirect.Regularity] in
lemma slots_extend (p : IX m → IX k) (f : IX k → IX l) (i : IX (dim k m)) :
    slots (f ∘ p) (extend m f i) = f (slots p i) := by
  refine split (k:=k) (m:=m) i ?_ ?_ <;> intro j <;> simp

omit [FiniteDirect.Regularity] in
lemma slots_congr {p q : IX m → IX k} {u : I} {t : S k} {w : S m}
    (e : ∀ j, w.val j ≠ 0 → p j = q j)
    (i : IX (dim k m)) (hi : (join u t w).val i ≠ 0) : slots p i = slots q i := by
  revert hi
  refine split (k:=k) (m:=m) i ?_ ?_
  · intro j _
    simp
  · intro j h
    rw [slots_tail,slots_tail]
    apply e
    intro he
    exact h (by simp [he])

def fromPivot (i : IX k) (a : Strings (Model n) k) (g : Axes n) : FramedString n k where
  str := a
  M j := derivative (a.val.2 i j) * g
  frame j l := by
    let b := normalSimplex (Model n) k a
    change b.val j l * (b.val i j * g) = b.val i l * g
    rw [← mul_assoc,← b.property.product]

def augment (p : IX m → IX k) (a : Strings (Model n) k) (g : Axes n) :
    FramedString n (dim k m) := restrict (slots p) (fromPivot (p 0) a g)

lemma augment_extend (p : IX m → IX k) (f : IX k → IX l)
    (a : Strings (Model n) l) (g : Axes n) :
    restrict (extend m f) (augment (f ∘ p) a g) =
      augment p (restrictΓ (Model n) f a) g := by
  have e : slots (f ∘ p) ∘ extend m f = f ∘ slots p := funext (slots_extend p f)
  exact congrArg (fun v => restrict v (fromPivot (f (p 0)) a g)) e

def blend (p : IX m → IX k) (t : S k) (a : Strings (Model n) k)
    (g : Axes n) (u : I) (w : S m) : Framed n :=
  (augment p a g).point (join u t w)

lemma blend_face (p : IX m → IX k) (i : IX (k+1))
    (t : S k) (a : Strings (Model n) (k+1)) (g : Axes n) (u : I) (w : S m) :
    blend (i.succAbove ∘ p) (Hur.insert i t) a g u w =
      blend p t (restrictΓ (Model n) i.succAbove a) g u w := by
  unfold blend
  rw [point_extend,augment_extend]

lemma blend_congr {p q : IX m → IX k} (t : S k) (a : Strings (Model n) k)
    {g h : Axes n} (u : I) {w : S m} (e : ∀ j, w.val j ≠ 0 → p j = q j)
    (d : derivative (a.val.2 (p 0) (q 0)) * g = h) :
    blend p t a g u w = blend q t a h u w := by
  apply FramedString.point_congr
  · intro i hi
    exact congrArg a.val.1 (slots_congr e i hi)
  · intro i j hi hj
    exact congrArg₂ a.val.2 (slots_congr e i hi) (slots_congr e j hj)
  · intro i hi
    let b := normalSimplex (Model n) k a
    change b.val (p 0) (slots p i) * g = b.val (q 0) (slots q i) * h
    change b.val (p 0) (q 0) * g = h at d
    rw [slots_congr e i hi,← d,← mul_assoc,← b.property.product]

lemma blend_left (p : IX m → IX k) (t : S k) (a : Strings (Model n) k)
    (g : Axes n) (w : S m) :
    blend p t a g 0 w = (fromPivot (p 0) a g).point t := by
  unfold blend
  rw [point_head]
  have e : slots p ∘ head m = id := funext (slots_head p)
  change (restrict (slots p ∘ head m) (fromPivot (p 0) a g)).point t = _
  rw [e]
  rfl

lemma blend_right (p : IX m → IX k) (t : S k) (a : Strings (Model n) k)
    (g : Axes n) (w : S m) :
    blend p t a g 1 w = (restrict p (fromPivot (p 0) a g)).point w := by
  unfold blend
  rw [point_tail]
  have e : slots p ∘ tail k = p := funext (slots_tail p)
  change (restrict (slots p ∘ tail k) (fromPivot (p 0) a g)).point w = _
  rw [e]

abbrev Params (n m : ℕ) := Axes n × I × S m

lemma blend_continuous (n : ℕ) (p : IX m → IX k) :
    Continuous (fun x : (S k × Strings (Model n) k) × Params n m =>
      blend p x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  apply FramedString.continuous_point
  · exact (restrictΓ _ (slots p)).continuous.comp (continuous_snd.comp continuous_fst)
  · intro i
    have h : Continuous (fun x : (S k × Strings (Model n) k) × Params n m =>
        x.1.2.val.2 (p 0) (slots p i)) :=
      (continuous_apply (slots p i)).comp ((continuous_apply (p 0)).comp
        (continuous_snd.comp (continuous_snd.comp continuous_fst).subtype_val))
    exact (continuous_derivative.comp h).mul (continuous_fst.comp continuous_snd)
  · apply continuous_join <;> fun_prop

end FiniteOrderTools.FiniteGerms.ReadCut
