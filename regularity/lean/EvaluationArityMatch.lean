import EvaluationArity
/-!
# Actual face compatibility at arbitrary arity and positive input weight

A list of selections and pairwise products covers the outer and interior
face maps of the inhomogeneous bar complex. The scale t is shared, and
the lower input and upper output thresholds are independent.
-/
noncomputable section
namespace HaefligerThurston.Evaluation.Slots.Arity
open Hopf Polynomial
attribute [local instance] Slots.coeffRing
variable {ι J : Type} [Fintype ι] [DecidableEq ι] {s₀ s t : ℝ}
    {j r a b N M d : ℕ}

inductive Selection (r : ℕ) where
  | one (i : Fin r)
  | merge (i j : Fin r)

abbrev Fields (ι J : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) := Fin r → Vec ι J

def args (d N : ℕ) (U : Fields ι J r) : Args ι J r :=
  fun p => normalize d N (U p.1) p.2

def formal (ι : Type) [Fintype ι] [DecidableEq ι] (d N : ℕ) (hs : 0 < s₀) :
    Selection r → ι → (A ι r)[X]
  | .one i => raw ι i
  | .merge i j => Evaluation.insert (Poly.poly (D ι r)) (X^d) (cut ι r hs) (terms N)
      (raw ι i) (raw ι j)

variable (U : Fields ι J r) (hu : ∀ i l, U i l ∈ region ι J 0)

def operands (d : ℕ) : Selection r → Vec ι J
  | .one i => U i
  | .merge i j => face d (U i) (U j) (fun l => region_le zero_le_one (hu i l))

lemma operand_formula (d : ℕ) (i j : Fin r) (p : Data ι J) (x : Smooth.Space ι) :
    points (translate d (operands U hu d (.merge i j))) p x =
      points (translate d (U i)) p (points (translate d (U j)) p x) :=
  face_value d (U i) (U j) _ p x

lemma inside (d : ℕ) (f : Selection r) :
    ∀ i, operands U hu d f i ∈ region ι J 0 := by
  cases f with
  | one i => exact hu i
  | merge i j => exact face_support _ _ _ _ (hu i) (hu j)

def normalized_motion (hd : 0 < d) (N : ℕ) (i : Fin r) : Motion ι J d :=
  Motion.make (existence ι) hd (normalize d N (U i))
    (fun l => region_le zero_le_one (normalize_support d N (hu i) l))

lemma raw_component (d N : ℕ) (i : Fin r) :
    (evalP (args d N U)).hom ∘ raw ι i = normalize d N (U i) :=
  funext fun l => evalP_raw _ _ l

lemma compatibility (hd : 0 < d) (N : ℕ) (hs : 0 < s₀) (f : Selection r) :
    Close (time ι J) N
      ((evalP (args d N U)).hom ∘ formal ι d N hs f)
      (normalize d N (operands U hu d f)) := by
  cases f with
  | one i =>
    rw [formal,raw_component,operands]
    exact fun _ => Cong.refl _ _ _
  | merge i j =>
    rw [formal,(evalP (args d N U)).insert_map,RingHom.map_pow,evalP_X,evalP_cut,
      raw_component,raw_component]
    have eq := insert_inner (plateau ι J hs) (region_stable ι J 0) (time ι J^d)
      (normalize_support d N (hu i)) (normalize_support d N (hu j)) (terms N)
    refine Eq.mp (congrArg (fun z => Close (time ι J) N z
      (normalize d N (operands U hu d (.merge i j)))) eq.symm) ?_
    have q := normalized_face (bch2 N) (normalized_motion U hu hd N i)
      (normalized_motion U hu hd N j) (U:=U i) (V:=U j)
      (fun l => region_le zero_le_one (hu i l)) rfl rfl
    exact fun l => (q l).symm.power.weaken (Nat.le_mul_of_pos_left _ hd)

def substitution (ι : Type) [Fintype ι] [DecidableEq ι] (d N : ℕ) (hs : 0 < s₀)
    (F : Fin j → Selection r) : Substitution ι j r :=
  fun p => formal ι d N hs (F p.1) p.2

/-- The error is measured at the smaller stage cutoff M. There is no
additional loss on the merged slot, even for the actual product. -/
theorem face_compatibility (hd : 0 < d) (hs₀ : 0 < s₀) (hs : 0 ≤ s)
    (h : s < t) (ht : t ≤ 1) (hb : 1 ≤ b) (ha : b ≤ a) (hm : M ≤ N)
    (F : Fin j → Selection r) (w : FreeGroup (Jet ι j s a N)) :
    Error M
      (actual ((alphabet ht hb M (args d N U)).word (existence ι)
        (FreeGroup.map (send hs h ha hm (substitution ι d N hs₀ F)) w)))
      (actual ((alphabet (h.le.trans ht) (hb.trans ha) N
        (args d N (operands U hu d ∘ F))).word (existence ι) w)) :=
  word_send hs h ht hb ha hm _ _ _
    (fun p => (compatibility U hu hd N hs₀ (F p.1) p.2).weaken hm) w

end HaefligerThurston.Evaluation.Slots.Arity
