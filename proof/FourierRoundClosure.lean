import FourierRoundPrice
/-!
# Finite restriction to the actual differential closure of any active labels
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Round
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι I J : Type} [Fintype ι] {D C k n m p r v ν L : ℕ}
  {s i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I (Actual ι)} {w : Col (I × J) (Actual ι)} {a b : Actual ι}
  {S : Scale.Tags I} {V : Scale.Tags J} {F : Set I} {P : Wall.Price}
  {X : Matrix (shape (Actual ι)) h} {Y : Matrix (shape (Actual ι)) l}
  {Z : ℕ → Set (Lifts ι)} {U : Set (Lifts ι)} {δ : ℝ}
  {g : Age.Grades h ν}

open scoped Classical

def children (X : Matrix (shape (Actual ι)) h) (A : Finset I) :=
  A.biUnion fun i => (pack (X.row i)).support.image Prod.fst

def reach (X : Matrix (shape (Actual ι)) h) : ℕ → Finset I → Finset I
  | 0, A => A
  | p+1, A => A ∪ reach X p (children X A)

variable {A : Finset I}

lemma size_union {α β : Type} [DecidableEq β] {S : Finset α} {f : α → Finset β}
    (a : ∀ i∈S, (f i).card ≤ L) : (S.biUnion f).card ≤ S.card*L := by
  apply Finset.card_biUnion_le.trans
  exact (Finset.sum_le_sum a).trans_eq (by rw [Finset.sum_const,smul_eq_mul])

lemma child (x : i∈A) {t : Pin I (Actual ι)} (e : t∈(pack (X.row i)).support) :
    t.1 ∈ children X A :=
  Finset.mem_biUnion.mpr ⟨i,x,Finset.mem_image.mpr ⟨t,e,rfl⟩⟩

lemma members (X : Matrix (shape (Actual ι)) h) (p : ℕ) (A : Finset I) :
    A ⊆ reach X p A := by
  cases p with
  | zero => exact Finset.Subset.refl _
  | succ p => exact Finset.subset_union_left

lemma children_lower (e : ∀ i∈A, h i < m+1) :
    ∀ i∈children X A, h i < m := by
  intro j hj
  obtain ⟨i,hi,v⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp v
  exact (Age.Rule.pin_drop (X.small i) ht).trans_le (Nat.le_of_lt_succ (e _ hi))

lemma reach_closed (e : ∀ i∈A, h i<m) : Closed X (reach X m A) := by
  induction m generalizing A with
  | zero =>
    intro i hi
    exact False.elim (Nat.not_lt_zero _ (e i hi))
  | succ m ih =>
    intro i hi t ht
    rw [Finset.mem_coe,reach,Finset.mem_union] at hi ⊢
    rcases hi with hy|hy
    · exact Or.inr (members X m _ (child hy ht))
    · exact Or.inr (ih (children_lower e) _ hy _ ht)

lemma children_in (e : Closed X F) (a : ↑A ⊆ F) : ↑(children X A) ⊆ F := by
  intro j hj
  obtain ⟨i,hi,v⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp v
  exact e i (a hi) t ht

lemma reach_inside (e : Closed X F) (a : ↑A ⊆ F) (m : ℕ) : ↑(reach X m A) ⊆ F := by
  induction m generalizing A with
  | zero => exact a
  | succ m ih =>
    intro j hj
    exact (Finset.mem_union.mp hj).elim (fun t => a t) (fun t => ih (children_in e a) t)

lemma width_children (u : Data X F Z g C p L δ) (a : ↑A ⊆ F) :
    (children X A).card ≤ A.card*L :=
  size_union (fun i hi => Finset.card_image_le.trans
    (support_width (u.width i (a hi)) (fun _ h => h)))

lemma width_reach (u : Data X F Z g C p L δ) (a : ↑A ⊆ F) (m : ℕ) :
    (reach X m A).card ≤ A.card*(1+L)^m := by
  induction m generalizing A with
  | zero => simp [reach]
  | succ m ih =>
    rw [reach,pow_succ]
    have b := ih (children_in u.closed a)
    have d := Nat.mul_le_mul_right ((1+L)^m) (width_children u a)
    have h : 1 ≤ (1+L)^m := Nat.one_le_pow _ _ (by omega)
    apply (Finset.card_union_le _ _).trans
    apply (Nat.add_le_add (Nat.le_mul_of_pos_right A.card h) (b.trans d)).trans
    exact le_of_eq (by ring)

theorem prune (u : Data X F Z g C p L δ) (a : ↑A ⊆ F) :
    A ⊆ reach X p A ∧ ↑(reach X p A) ⊆ F ∧
    (reach X p A).card ≤ A.card*(1+L)^p ∧ Data X (reach X p A) Z g C p L δ :=
  ⟨members _ _ _,reach_inside u.closed a _,width_reach u a _,
    u.narrow (reach_inside u.closed a _) (reach_closed (fun _ h => u.low _ (a h)))⟩

end HaefligerThurston.Fourier.Tower.Round
