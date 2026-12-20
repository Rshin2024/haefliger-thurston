import FiniteSlotPairs

/-!
# Relations preserved by both stages of fragmentation

The equality of observations in a second plot model only needs to
respect affine parameter restriction. On the actual Euclidean slot
every equality of local inverse charts at specified centers qualifies.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement
open Diagram.Grid Trees
open AffinePlot (Point bary)
open ThinArray.Slit (pairs pairs_grade)

variable {n m : ℕ} {M : Model}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {a : List (Weight E)} {A : Action M}

structure Test (A : Action M) where
  same : ∀ {n}, M.obj n → M.obj n → Prop
  equiv : ∀ n, Equivalence (same (n:=n))
  sample : ∀ {n m} {x y : M.obj n}, same x y → ∀ v : Fin (m+1) → Point n,
    same (A.sample x v) (A.sample y v)

structure Law (A : Action M) (a : List (Weight E)) extends Test (combined (E:=E) A) where
  apply : ∀ {n m} {x y : (slots E M).obj n} {v : Fin (m+1) → Position E n},
    (∀ i, v i ∈ trees _ a) → Applied x.1 v → Applied y.1 v → same x y →
      same (graph A x v) (graph A y v)

structure Condition (A : Action M) (a : List (Weight E)) where
  holds : ∀ {n}, (slots E M).obj n → Prop
  sample : ∀ {n m} {x : (slots E M).obj n}, holds x → ∀ v : Fin (m+1) → Point n,
    holds ((combined A).sample x v)
  apply : ∀ {n m} {x : (slots E M).obj n} {v : Fin (m+1) → Position E n},
    (∀ i, v i ∈ trees _ a) → Applied x.1 v → holds x → holds (graph A x v)

def Test.exactly (A : Action M) : Test A where
  same := Eq
  equiv _ := ⟨Eq.refl,Eq.symm,Eq.trans⟩
  sample h _ := h ▸ rfl

def Test.blind (A : Action M) : Test A where
  same _ _ := True
  equiv _ := ⟨fun _ => trivial,fun _ => trivial,fun _ _ => trivial⟩
  sample _ _ := trivial

lemma sample_align {x y : Plot E n} {u v : E} (h : Align x.val y.val u v)
    (r : Fin (m+1) → Point n) :
    Align (x.pull r).val (y.pull r).val u v :=
  have hc : Continuous (bary r) :=
    ((AffinePlot.interpolate r).continuous.comp continuous_subtype_val).subtype_mk _
  (h.pull hc).shift _ _

def Test.region (T : Test A) (h : ∀ w ∈ a, Good w) (D : Set E) : Law A a where
  same x y := (∀ z ∈ D, Align x.1.val y.1.val z z) ∧ T.same x.2 y.2
  equiv _ := ⟨fun _ => ⟨fun _ _ => Align.refl _ _,(T.equiv _).refl _⟩,
    fun hx => ⟨fun z hz => (hx.1 z hz).symm,(T.equiv _).symm hx.2⟩,
    fun hx hy => ⟨fun z hz => (hx.1 z hz).trans (hy.1 z hz),(T.equiv _).trans hx.2 hy.2⟩⟩
  sample hx v := ⟨fun z hz => sample_align (hx.1 z hz) v,T.sample hx.2 v⟩
  apply hv hx hy e := ⟨fun z hz => eval_same h hv (e.1 z hz) hx hy,T.sample e.2 _⟩

def Test.forget (T : Test A) (a : List (Weight E)) : Law A a where
  same x y := T.same x.2 y.2
  equiv _ := ⟨fun _ => (T.equiv _).refl _,fun h => (T.equiv _).symm h,
    fun h k => (T.equiv _).trans h k⟩
  sample h v := T.sample h v
  apply _ _ _ e := T.sample e _

def Condition.periodic (A : Action M) (h : ∀ w ∈ a, Good w) (S : E → E → Prop)
    (e : ∀ x y, S x y → ∀ w ∈ a, Match w x y) : Condition A a where
  holds x := ∀ z t, S z t → Align x.1.val x.1.val z t
  sample hx v := fun z t hst => sample_align (hx z t hst) v
  apply hv hx hp := fun z t hst => eval_align h hv (e z t hst) (hp z t hst) hx hx

def Condition.fixes (A : Action M) (a : List (Weight E)) (D : Set E) : Condition A a where
  holds x := ∀ t, ∀ z ∈ D, x.1.val t z = z
  sample := by
    intro n m x hx v t z hz
    change (x.1.pull v).val t z = z
    rw [Plot.pull_apply]
    exact (show x.1.val (bary v t) ((x.1.val (v (Fin.last m))).symm z) = z by
      rw [(x.1.val _).symm_apply_eq.mpr (hx _ _ hz).symm,hx _ _ hz])
  apply := by
    intro n m x v hv he hx t z hz
    obtain ⟨f,hf,hg⟩ := he
    change (evaluate x.1 v).val t z = z
    rw [eval_of hf hg]
    have e (s) : (f s).symm z = z := by
      rw [hg]
      exact (x.1.val _).symm_apply_eq.mpr (hx _ _ hz).symm
    change f t ((f (AffinePlot.last m)).symm z) = z
    rw [e]
    exact (f t).eq_symm_apply.mp (e t).symm

end HaefligerThurston.FiniteSlot
