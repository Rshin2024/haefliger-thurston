import FiniteDirect.AboveBox

/-!
# The class of two cubical maps with separated supports

The interpolating clock is constant at the separating level in the
middle and runs at double speed at either end. Precomposing with this
clock gives the ordinary binary concatenation of cubical loops.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Hur Set
open scoped Topology unitInterval
variable {k : ℕ} [NeZero k] {Y : Type} [TopologicalSpace Y] {y : Y}

abbrev GroupAt (k : ℕ) (y : Y) := Additive (π_ k Y y)
def record (f : Cubical k y) : GroupAt k y := Additive.ofMul (Quotient.mk' f)

omit [NeZero k] in
lemma same_record {f g : Cubical k y} :
    record f = record g ↔ GenLoop.Homotopic f g := Quotient.eq

def clamp (x : ℝ) : I := projIcc 0 1 zero_le_one x

def clock (c t : I) : I :=
  min (clamp (2*t.val)) (max c (clamp (2*t.val-1)))

lemma clock_low (c t : I) (h : t.val ≤ 1/2) :
    clock c t = min (clamp (2*t.val)) c := by
  have e : clamp (2*t.val-1) = 0 := projIcc_of_le_left _ (by linarith)
  rw [clock,e,max_eq_left (show (0:I) ≤ c from c.property.1)]

lemma clock_high (c t : I) (h : 1/2 ≤ t.val) :
    clock c t = max c (clamp (2*t.val-1)) := by
  have e : clamp (2*t.val) = 1 := projIcc_of_right_le _ (by linarith)
  rw [clock,e]
  exact min_eq_right (max c (clamp (2*t.val-1))).property.2

lemma clock_end (c t : I) (h : t = 0 ∨ t = 1) : clock c t = t := by
  rcases h with rfl|rfl
  · rw [clock_low _ _ (by norm_num)]
    have e : clamp (2*(0:I).val) = 0 := projIcc_of_le_left _ (by norm_num)
    rw [e,min_eq_left (show (0:I) ≤ c from c.property.1)]
  · rw [clock_high _ _ (by norm_num)]
    have e : clamp (2*(1:I).val-1) = 1 := projIcc_of_right_le _ (by norm_num)
    rw [e,max_eq_right (show c ≤ (1:I) from c.property.2)]

def accelerate (c : I) (u : B k) : B k := Function.update u 0 (clock c (u 0))

lemma record_accelerate (f : Cubical k y) (c : I) :
    ∃ g : Cubical k y, record f = record g ∧ ∀ u, g u = f (accelerate c u) := by
  have ha : Continuous (accelerate (k:=k) c) := by
    unfold accelerate clock clamp
    apply continuous_id.update
    fun_prop
  have hb (u : B k) (i : Fin k) (hi : u i = 0 ∨ u i = 1) :
      accelerate c u i = u i := by
    by_cases e : i = 0
    · subst i
      rw [accelerate,Function.update_self]
      exact clock_end _ _ hi
    exact Function.update_of_ne e _ _
  obtain ⟨g,hg,eg⟩ := deform_cube f ha hb
  exact ⟨g,same_record.mpr hg,eg⟩

lemma record_cut (f l r : Cubical k y) (c : I)
    (left : ∀ u, u 0 ≤ c → f u = l u) (right : ∀ u, c ≤ u 0 → f u = r u)
    (zl : ∀ u, c ≤ u 0 → l u = y) (zr : ∀ u, u 0 ≤ c → r u = y) :
    record f = record r + record l := by
  obtain ⟨g,hg,eg⟩ := record_accelerate f c
  have sep (u : B k) : f (Function.update u 0 c) = y := by
    rw [left _ (by simp),zl _ (by simp)]
  have he : g = GenLoop.transAt 0 l r := by
    apply GenLoop.ext
    intro u
    rw [eg]
    unfold accelerate GenLoop.transAt
    simp only [GenLoop.coe_copy]
    split
    · rename_i h
      rw [clock_low _ _ h]
      rcases le_total (clamp (2*(u 0).val)) c with e|e
      · rw [min_eq_left e]
        exact left _ (by rw [Function.update_self]; exact e)
      rw [min_eq_right e,sep,zl _ (by rw [Function.update_self]; exact e)]
    · rename_i h
      rw [clock_high _ _ (le_of_not_ge h)]
      rcases le_total c (clamp (2*(u 0).val-1)) with e|e
      · rw [max_eq_right e]
        exact right _ (by rw [Function.update_self]; exact e)
      rw [max_eq_left e,sep,zr _ (by rw [Function.update_self]; exact e)]
  rw [hg,he]
  exact congrArg Additive.ofMul (HomotopyGroup.mul_spec (i:=0) (p:=r) (q:=l)).symm

end FiniteOrderTools.FiniteGerms.Above
