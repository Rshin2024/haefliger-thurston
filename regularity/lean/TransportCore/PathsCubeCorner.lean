import TransportCore.PathsCharge

/-! Local and total cell counts in a grid. -/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Refinement Refinement.Tuples
open scoped Classical

variable {n M : ℕ} {g : List ℕ} {c : Cell n}

def Cell.uses : {n : ℕ} → Cell n → List ℕ → Prop
  | 0,.unit,g => g = []
  | _+1,.point i c,g => ∃ t, g = i::t ∧ c.uses t
  | _+1,.edge i c,g => ∃ j t, g = j::t ∧ (j=i ∨ j=i+1) ∧ c.uses t

def Cell.anchor : {n : ℕ} → Cell n → List ℕ
  | 0,.unit => []
  | _+1,.point i c => i::c.anchor
  | _+1,.edge i c => i::c.anchor

lemma Cell.at_anchor (c : Cell n) : c.uses c.anchor := by
  induction c with
  | unit => rfl
  | point _ _ ih => exact ⟨_,rfl,ih⟩
  | edge _ _ ih => exact ⟨_,_,rfl,.inl rfl,ih⟩

lemma Cell.uses.length (e : c.uses g) : g.length = n := by
  induction c generalizing g with
  | unit => rw [show g=[] from e];rfl
  | point i c ih =>
    obtain ⟨u,rfl,h⟩ := e
    rw [List.length_cons,ih h]
  | edge i c ih =>
    obtain ⟨_,u,rfl,_,h⟩ := e
    rw [List.length_cons,ih h]

def cells : (n M : ℕ) → Finset (Cell n)
  | 0,_ => {.unit}
  | n+1,M =>
    let p := Finset.range (M+1) ×ˢ cells n M
    p.image (fun q => Cell.point q.1 q.2) ∪ p.image (fun q => Cell.edge q.1 q.2)

lemma mem_cells (e : c.fits M) : c ∈ cells n M := by
  induction c with
  | unit => simp [cells]
  | point i c ih =>
    rw [cells]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(i,c),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le e.1),ih e.2⟩,rfl⟩)
  | edge i c ih =>
    rw [cells]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(i,c),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le e.1.le),ih e.2⟩,rfl⟩)

lemma cells_count (n M : ℕ) : (cells n M).card ≤ (2*(M+1))^n := by
  induction n with
  | zero => simp [cells]
  | succ n ih =>
    rw [cells,pow_succ']
    refine (Finset.card_union_le _ _).trans ((Nat.add_le_add Finset.card_image_le
      Finset.card_image_le).trans ?_)
    rw [Finset.card_product,Finset.card_range,← two_mul,mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)

def star : (n : ℕ) → List ℕ → Finset (Cell n)
  | 0,_ => {.unit}
  | _+1,[] => ∅
  | n+1,i::g => (star n g).image (Cell.point i) ∪ (star n g).image (Cell.edge i) ∪
    (star n g).image (Cell.edge (i-1))

lemma mem_star (e : c.uses g) : c ∈ star n g := by
  induction c generalizing g with
  | unit => simp [star]
  | point i c ih =>
    obtain ⟨g,rfl,h⟩ := e
    rw [star]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (ih h)))
  | edge i c ih =>
    obtain ⟨j,g,rfl,a,h⟩ := e
    rcases a with rfl|rfl
    · rw [star]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ih h)))
    rw [star,Nat.add_sub_cancel]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (ih h))

lemma star_count (n : ℕ) (g : List ℕ) : (star n g).card ≤ 3^n := by
  induction n generalizing g with
  | zero => simp [star]
  | succ n ih =>
    cases g with
    | nil => simp [star]
    | cons i g =>
      rw [star,pow_succ']
      refine (Finset.card_union_le _ _).trans ((Nat.add_le_add
        ((Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le))
        Finset.card_image_le).trans ?_)
      have h := ih g
      omega

lemma sum_ticket (m d : ℕ) (g : List ℕ) (f : Cell n → ℕ) (r : Finset (Cell n))
    (a : ∀ c, f c ≤ m) (b : ∀ c, ¬ c.uses g → f c = 0) (w : 3^n*m ≤ d) :
    ∑ c ∈ r, f c ≤ d := by
  calc
    _ = ∑ c ∈ r ∩ star n g, f c := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      exact fun c hc hu => b _ fun e => hu (Finset.mem_inter.mpr ⟨hc,mem_star e⟩)
    _ ≤ ∑ _ ∈ r ∩ star n g, m := Finset.sum_le_sum fun c _ => a c
    _ ≤ d := by
      rw [Finset.sum_const,smul_eq_mul]
      exact (Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_right).trans
        (star_count n g))).trans w

end FiniteOrderTools.Paths.Cube
