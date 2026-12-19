import AssemblyRates
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Smooth simultaneous packing in real Banach spaces

For each slot we are given smooth transported displacements with
fixed-order derivative estimates. The theorem gives smoothness at
all accumulation points, rapid estimates for the packed displacement,
the support rule, compatibility with products, and actual inverse maps.
-/

namespace HaefligerThurston.Assembly.Smooth
noncomputable section
open Rates Real
open scoped ContDiff

variable {I S E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {s : I → S} {A : I → ℝ} {L : S → ℝ}

def total (s : I → S) (f : I → E → F) (o : S) (x : E) :=
  ∑' i : {i // s i = o}, f i.val x

/-- A possibly different majorant for every derivative order. -/
structure Uniform (A : I → ℝ) (f : I → E → F) where
  smooth : ∀ i, ContDiff ℝ ∞ (f i)
  bound : ℕ → I → ℝ
  control : ∀ k i x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ bound k i
  rapid : ∀ k, Rapid A (bound k)

namespace Uniform

variable {f : I → E → F}

def of_cost (smooth : ∀ i, ContDiff ℝ ∞ (f i)) (b : ℕ → I → ℝ) (r : ∀ k, Rapid A (b k))
    (K d : ℕ → ℝ) (hk : ∀ k, 0 ≤ K k) (hd : ∀ k, 0 ≤ d k)
    (cost : ∀ k i x, ‖iteratedFDeriv ℝ k (f i) x‖ ≤ K k * exp (d k * A i) * b k i) :
    Uniform A f where
  smooth := smooth
  bound k i := K k * exp (d k * A i) * b k i
  control := cost
  rapid k := (r k).cost (hk k) (hd k) fun _ => le_rfl

lemma nonneg (h : Uniform A f) (k : ℕ) (i : I) : 0 ≤ h.bound k i :=
  (norm_nonneg _).trans (h.control k i 0)

lemma summable (h : Uniform A f) (g : Growth s A) (a : ∀ i, 0 ≤ A i) (o : S) (k : ℕ) :
    Summable (fun i : {i // s i = o} => h.bound k i.val) :=
  g.summable a (h.rapid k) (h.nonneg k) o

variable [CompleteSpace F]

lemma termwise (h : Uniform A f) (g : Growth s A) (a : ∀ i, 0 ≤ A i) (o : S) (k : ℕ) (x : E) :
    iteratedFDeriv ℝ k (total s f o) x =
      ∑' i : {i // s i = o}, iteratedFDeriv ℝ k (f i.val) x :=
  iteratedFDeriv_tsum_apply (N := ⊤)
    (f := fun i : {i // s i = o} => f i.val)
    (v := fun k i => h.bound k i.val)
    (fun i => h.smooth i.val) (fun k _ => h.summable g a o k)
    (fun k i x _ => h.control k i.val x) le_top x

/-- Smooth extension across arbitrary accumulation sets and a uniform
estimate on each derivative at the required outer scale. -/
def packed (h : Uniform A f) (g : Growth s A) (a : ∀ i, 0 ≤ A i) (l : ∀ i, L (s i) ≤ A i) :
    Uniform L (total s f) where
  smooth o := contDiff_tsum (N := ⊤)
    (f := fun i : {i // s i = o} => f i.val)
    (v := fun k i => h.bound k i.val)
    (fun i => h.smooth i.val) (fun k _ => h.summable g a o k)
    (fun k i x _ => h.control k i.val x)
  bound k o := ∑' i : {i // s i = o}, h.bound k i.val
  control k o x := by
    rw [h.termwise g a]
    have e (i : {i // s i = o}) :
        ‖iteratedFDeriv ℝ k (f i.val) x‖ ≤ h.bound k i.val := h.control k _ _
    have u := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) e (h.summable g a o k)
    exact (norm_tsum_le_tsum_norm u).trans (u.tsum_le_tsum e (h.summable g a o k))
  rapid k := g.rapid a l (h.rapid k) (h.nonneg k)

end Uniform

variable {u v : I → E → E} {U : I → Set E}

def inside (U : I → Set E) (u : I → E → E) := ∀ i x, x ∉ U i → u i x = 0

def separate (s : I → S) (U : I → Set E) :=
  ∀ i j, s i = s j → i ≠ j → Disjoint (U i) (U j)

def act (u : E → E) (x : E) := x + u x

def product (u v : E → E) (x : E) := v x + u (act v x)

section Operations
omit [NormedSpace ℝ E]

lemma act_product (u v : E → E) : act (product u v) = act u ∘ act v := by
  funext x
  simp [act,product,add_assoc]

lemma at_slot (h : separate s U) (hu : inside U u) (i : I) {x : E} (hx : x ∈ U i) :
    total s u (s i) x = u i x := by
  unfold total
  apply tsum_eq_single (⟨i,rfl⟩ : {j // s j = s i})
  intro j ne
  apply hu
  intro hj
  exact Set.disjoint_left.mp (h _ _ j.property (fun e => ne (Subtype.ext e))) hj hx

lemma outside (hu : inside U u) (o : S) {x : E} (hx : ∀ i, s i = o → x ∉ U i) :
    total s u o x = 0 := by
  have e (i : {i // s i = o}) : u i.val x = 0 := hu _ _ (hx _ i.property)
  unfold total
  simp_rw [e]
  exact tsum_zero

lemma supported (hu : inside U u) (o : S) {K : Set E}
    (b : ∀ i, s i = o → U i ⊆ K) : Function.support (total s u o) ⊆ K := by
  intro x hx
  by_contra e
  exact hx (outside hu o fun i h v => e (b i h v))

lemma compact (hu : inside U u) (o : S) {K : Set E} (hk : IsCompact K)
    (b : ∀ i, s i = o → U i ⊆ K) : HasCompactSupport (total s u o) :=
  HasCompactSupport.of_support_subset_isCompact hk (supported hu o b)

lemma product_inside (hu : inside U u) (hv : inside U v) :
    inside U (fun i => product (u i) (v i)) := by
  intro i x h
  simp [product,act,hv i x h,hu i x h]

/-- A slot map with an inverse fixed on the complement keeps that slot. -/
lemma preserves (hu : inside U u) (h : ∀ i, Function.LeftInverse (act (u i)) (act (v i))) :
    ∀ i, Set.MapsTo (act (v i)) (U i) (U i) := by
  intro i x hx
  by_contra v'
  have e := h i x
  change act (v i) x + u i (act (v i) x) = x at e
  rw [hu _ _ v',add_zero] at e
  exact v' (e.symm ▸ hx)

/-- This also gives the formula for the constant right multiplication
used to normalize a simultaneous plot. -/
theorem multiply (h : separate s U) (hu : inside U u) (hv : inside U v)
    (stay : ∀ i, Set.MapsTo (act (v i)) (U i) (U i)) (o : S) :
    act (total s (fun i => product (u i) (v i)) o) =
      act (total s u o) ∘ act (total s v o) := by
  funext x
  by_cases k : ∃ i, s i = o ∧ x ∈ U i
  · obtain ⟨i,rfl,hx⟩ := k
    change x + _ = act (total s u (s i)) (x + total s v (s i) x)
    rw [at_slot h (product_inside hu hv) i hx,at_slot h hv i hx]
    change act (product (u i) (v i)) x =
      act (v i) x + total s u (s i) (act (v i) x)
    rw [at_slot h hu i (stay i hx),act_product]
    rfl
  · have e : ∀ i, s i = o → x ∉ U i := fun i a b => k ⟨i,a,b⟩
    simp [act,outside (product_inside hu hv) o e,outside hu o e,outside hv o e]

theorem inverse (h : separate s U) (hu : inside U u) (hv : inside U v)
    (left : ∀ i, Function.LeftInverse (act (u i)) (act (v i))) (o : S) :
    Function.LeftInverse (act (total s u o)) (act (total s v o)) := by
  intro x
  change (act (total s u o) ∘ act (total s v o)) x = x
  rw [← multiply h hu hv (preserves hu left)]
  have e (i : I) : product (u i) (v i) x = 0 := by
    have a : act (product (u i) (v i)) x = x := by rw [act_product]; exact left i x
    exact add_left_cancel (a.trans (add_zero x).symm)
  change x + (∑' i : {i // s i = o}, product (u i.val) (v i.val) x) = x
  simp [e]

end Operations

/-- The packed transformations are mutually inverse and smooth on
the entire space. The packed displacements satisfy the outer estimates. -/
theorem diffeomorphisms [CompleteSpace E] (g : Growth s A)
    (a : ∀ i, 0 ≤ A i) (l : ∀ i, L (s i) ≤ A i)
    (f : Uniform A u) (b : Uniform A v) (h : separate s U)
    (hu : inside U u) (hv : inside U v)
    (left : ∀ i, Function.LeftInverse (act (u i)) (act (v i)))
    (right : ∀ i, Function.LeftInverse (act (v i)) (act (u i))) :
    Nonempty (Uniform L (total s u)) ∧ Nonempty (Uniform L (total s v)) ∧
    ∀ o, ContDiff ℝ ∞ (act (total s u o)) ∧ ContDiff ℝ ∞ (act (total s v o)) ∧
      Function.LeftInverse (act (total s u o)) (act (total s v o)) ∧
      Function.LeftInverse (act (total s v o)) (act (total s u o)) := by
  let f' := f.packed g a l
  let b' := b.packed g a l
  exact ⟨⟨f'⟩,⟨b'⟩,fun o => ⟨contDiff_id.add (f'.smooth o),contDiff_id.add (b'.smooth o),
    inverse h hu hv left o,inverse h hv hu right o⟩⟩

end
end HaefligerThurston.Assembly.Smooth
