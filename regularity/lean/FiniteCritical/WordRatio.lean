import FiniteCritical.WordBounds

/-!
# Ordered ratios for a finite family of changes of coordinates

The prefix is the product of the moved letters, in the input order.
There is no need for an ordering on the index type or for distinct labels.
-/

namespace Critical.Word

open scoped commutatorElement

variable {G ι : Type*} [Group G]

def moved (g f : ι → G) (i : ι) : G := g i * f i * (g i)⁻¹

theorem moved_ratio (g f : ι → G) (i : ι) :
    f i * (moved g f i)⁻¹ = ⁅(g i)⁻¹,moved g f i⁆ := by
  simp [moved, commutatorElement_def, mul_assoc]

/-- Two commutators per original letter. The last argument is the prefix. -/
def ratios : List ι → (ι → G) → (ι → G) → G → List (G × G)
  | [], _, _, _ => []
  | i :: xs, g, f, c =>
    (c, f i * (moved g f i)⁻¹) :: ((g i)⁻¹, moved g f i) ::
      ratios xs g f (c * moved g f i)

theorem ratios_length (xs : List ι) (g f : ι → G) (c : G) :
    (ratios xs g f c).length = 2 * xs.length := by
  induction xs generalizing c with
  | nil => rfl
  | cons i xs ih =>
    simp only [ratios, List.length_cons, ih]
    omega

theorem ratios_prefix (xs : List ι) (g f : ι → G) (c : G) :
    eval (ratios xs g f c) * c * (xs.map (moved g f)).prod = c * (xs.map f).prod := by
  induction xs generalizing c with
  | nil => simp [ratios]
  | cons i xs ih =>
    let F := moved g f i
    let B := f i * F⁻¹
    calc
      _ = ⁅c,B⁆ * ⁅(g i)⁻¹,F⁆ *
          (eval (ratios xs g f (c*F)) * (c*F) * (xs.map (moved g f)).prod) := by
        simp only [ratios, eval_cons, List.map_cons, List.prod_cons, mul_assoc, F, B]
      _ = ⁅c,B⁆ * ⁅(g i)⁻¹,F⁆ * (c*F * (xs.map f).prod) := by rw [ih]
      _ = _ := by
        dsimp only [B,F]
        rw [← moved_ratio]
        simp [commutatorElement_def, mul_assoc]

/-- Formula (2) with the exact ordered list of commutators. -/
theorem ratios_eval (xs : List ι) (g f : ι → G) :
    (xs.map f).prod = eval (ratios xs g f 1) * (xs.map (moved g f)).prod := by
  simpa using (ratios_prefix xs g f 1).symm

theorem ratios_admissible (xs : List ι) (g f : ι → G) (P : G → Prop) (F : List G)
    {c : G} {n : ℕ} (hc : Short P n c)
    (h : ∀ i ∈ xs, P (f i) ∧ P (moved g f i) ∧ (g i)⁻¹ ∈ F) :
    Admissible (Short P (n + xs.length + 2)) F (ratios xs g f c) := by
  induction xs generalizing c n with
  | nil => intro p hp; simp [ratios] at hp
  | cons i xs ih =>
    rw [List.forall_mem_cons] at h
    have hf := Short.of h.1.1
    have hm := Short.of h.1.2.1
    intro p hp
    simp only [ratios, List.mem_cons] at hp
    rw [List.length_cons]
    rcases hp with rfl | rfl | hp
    · exact .inl ⟨hc.weaken (by omega), (hf.mul hm.inv).weaken (by omega)⟩
    · exact .inr (.inl ⟨h.1.2.2, hm.weaken (by omega)⟩)
    · rw [show n + (xs.length+1) + 2 = n + 1 + xs.length + 2 by omega]
      exact ih (hc.mul hm) h.2 p hp

/-- The ratio of the two products is admissible. A prefix uses at most
the number of columns, and every local difference uses two signed letters. -/
theorem ratios_rep (xs : List ι) (g f : ι → G) (P : G → Prop) (F : List G)
    (h : ∀ i ∈ xs, P (f i) ∧ P (moved g f i) ∧ (g i)⁻¹ ∈ F) :
    Rep (Short P (xs.length + 2)) F (2 * xs.length)
      ((xs.map f).prod * (xs.map (moved g f)).prod⁻¹) := by
  refine ⟨ratios xs g f 1, (ratios_length _ _ _ _).le, ?_, ?_⟩
  · simpa only [zero_add] using ratios_admissible xs g f P F (Short.one P 0) h
  · rw [ratios_eval xs g f, mul_inv_cancel_right]

theorem ratios_rep_of_list (xs : List ι) (g f : ι → G) (P : G → Prop) (F : List G)
    (h : ∀ i ∈ xs, P (f i) ∧ P (moved g f i) ∧ g i ∈ F) :
    Rep (Short P (xs.length + 2)) (F.map (·⁻¹)) (2 * xs.length)
      ((xs.map f).prod * (xs.map (moved g f)).prod⁻¹) := by
  apply ratios_rep
  intro i hi
  obtain ⟨hf,hm,hg⟩ := h i hi
  exact ⟨hf,hm,List.mem_map.mpr ⟨_,hg,rfl⟩⟩

end Critical.Word
