import PlusGermSign

/-!
# Ordered pairs of slots for a deformation fixing positive strings

The two copies of each vertex are consecutive. At the final time we
retain exactly one copy, selected independently at each vertex. The
relative order of the surviving copies is always the original order.
-/
noncomputable section
namespace HaefligerThurston.Geometric.Plus.Duplicate
open scoped Topology unitInterval Classical
open Hur (S)
variable {n k m : ℕ}

abbrev degree (k : ℕ) := k*2+1

def pairs (k : ℕ) : IX k × Fin 2 ≃ IX (degree k) :=
  finProdFinEquiv.trans (finCongr (show (k+1)*2 = degree k+1 by unfold degree; omega))

def place (i : IX k) (p : Fin 2) := pairs k (i,p)
def old (j : IX (degree k)) := ((pairs k).symm j).1
def bit (j : IX (degree k)) := ((pairs k).symm j).2

lemma pair_apply (i : IX k) (p : Fin 2) : pairs k (i,p) = place i p := rfl

lemma place_val (i : IX k) (p : Fin 2) : (place i p).val = p.val + 2*i.val := rfl

@[simp] lemma old_place (i : IX k) (p : Fin 2) : old (place i p) = i := by
  simp [old,place]

@[simp] lemma bit_place (i : IX k) (p : Fin 2) : bit (place i p) = p := by
  simp [bit,place]

lemma place_old (j : IX (degree k)) : place (old j) (bit j) = j :=
  (pairs k).apply_symm_apply j

lemma select_strict (u : IX k → Fin 2) : StrictMono (fun i => place i (u i)) := by
  intro i j h
  change i.val < j.val at h
  change (place i (u i)).val < (place j (u j)).val
  rw [place_val,place_val]
  omega

def along (f : IX k → IX m) (j : IX (degree k)) : IX (degree m) :=
  place (f (old j)) (bit j)

lemma along_strict {f : IX k → IX m} (h : StrictMono f) : StrictMono (along f) := by
  intro i j e
  rw [← place_old i,← place_old j] at e
  change (place _ _).val < (place _ _).val at e
  rw [place_val,place_val] at e
  change (place (f (old i)) (bit i)).val < (place (f (old j)) (bit j)).val
  rw [place_val,place_val]
  rcases lt_trichotomy (old i) (old j) with a|a|a
  · have d : (f (old i)).val < (f (old j)).val := h a
    omega
  · rw [a] at e ⊢
    omega
  · change (old j).val < (old i).val at a
    omega

def rate (M : G n) (s : I) : ℝ := if M = 1 then 0 else s.val

def chosenBit (M : G n) : Fin 2 := if M = 1 then 0 else 1

def lift (U : IX k → G n) (j : IX (degree k)) : G n :=
  if bit j = 0 then 1 else U (old j)

def weights (t : S k) (U : IX k → G n) (s : I) : S (degree k) where
  val j := if bit j = 0 then (1-rate (U (old j)) s) * t.val (old j)
    else rate (U (old j)) s * t.val (old j)
  property := by
    constructor
    · intro j
      have r : 0 ≤ rate (U (old j)) s ∧ rate (U (old j)) s ≤ 1 := by
        unfold rate
        split
        · exact ⟨le_rfl,zero_le_one⟩
        exact s.property
      dsimp only
      split
      · exact mul_nonneg (sub_nonneg.mpr r.2) (t.property.1 _)
      exact mul_nonneg r.1 (t.property.1 _)
    · rw [← (pairs k).sum_comp,Fintype.sum_prod_type]
      refine Eq.trans ?_ t.property.2
      apply Finset.sum_congr rfl
      intro i _
      rw [Fin.sum_univ_two]
      simp only [pair_apply,
        bit_place,old_place]
      simp only [ite_true,one_ne_zero,ite_false]
      ring

lemma weights_along (f : IX k → IX m) (w : S m) (t : S k) (U : IX m → G n)
    (s : I) (h : ∀ i, w.val (f i) = t.val i) (j : IX (degree k)) :
    (weights w U s).val (along f j) = (weights t (U ∘ f) s).val j := by
  simp only [weights,along,old_place,bit_place,Function.comp_apply,h]

lemma weights_start (t : S k) (U : IX k → G n) (i : IX k) :
    (weights t U 0).val (place i 0) = t.val i := by
  simp [weights,rate]

lemma weights_finish (t : S k) (U : IX k → G n) (i : IX k) :
    (weights t U 1).val (place i (chosenBit (U i))) = t.val i := by
  by_cases h : U i = 1 <;> simp [weights,chosenBit,rate,h]

lemma weights_fixed (t : S k) (s : I) (i : IX k) :
    (weights t (fun _ => (1:G n)) s).val (place i 0) = t.val i := by
  simp [weights,rate]

lemma lift_start (U : IX k → G n) (i : IX k) : lift U (place i 0) = 1 := by
  simp [lift]

lemma lift_finish (U : IX k → G n) (i : IX k) :
    lift U (place i (chosenBit (U i))) = U i := by
  by_cases h : U i = 1 <;> simp [lift,chosenBit,h]

lemma weights_cont {X : Type} [TopologicalSpace X] {t : X → S k} {s : X → I}
    (ht : Continuous t) (hs : Continuous s) (U : IX k → G n) :
    Continuous (fun x => weights (t x) U (s x)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  have c : Continuous (fun x => rate (U (old j)) (s x)) := by
    by_cases h : U (old j) = 1
    · simp only [rate,ite_eq_left h]
      exact continuous_const
    simp only [rate,ite_eq_right h]
    exact hs.subtype_val
  by_cases h : bit j = 0
  · simp only [ite_eq_left h]
    exact (continuous_const.sub c).mul ((continuous_apply _).comp ht.subtype_val)
  simp only [ite_eq_right h]
  exact c.mul ((continuous_apply _).comp ht.subtype_val)

end HaefligerThurston.Geometric.Plus.Duplicate
