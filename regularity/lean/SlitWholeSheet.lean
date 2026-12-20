import SlitAnchor

/-!
# A selected-sheet test detects agreement on the whole open sheet

The cofinite set works for every spatial point and every point of
the parameter simplex. Positive collar width is supplied by the
actual periodicity of the displacement near the two endpoints.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Reserved
open Rapid Filter Real Set AffinePlot Placement.Linear
open ThinArray.Sheet (E cuts slab Background Exterior)

variable {I D J P : Type} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {L : I → J → ℝ} {n : ℕ}

lemma ext_rep (hL : ∀ i j, 1 ≤ L i j) (x : Background a D P L) (j : J) :
    x ∈ Exterior a D P L j ↔
      ∀ᶠ i in cofinite, ∀ z ∈ slab D P j (L i j), raw x.val i z = z := by
  obtain ⟨w,hw⟩ := raw_fast x.val
  have h := (raw_periodic _).mp x.property
  have e : (⟨hw.classOf,(periodic_iff hw).mpr h⟩ : Background a D P L) = x :=
    Subtype.ext (Subtype.ext (raw_eq _))
  exact (congrArg (fun y => y ∈ Exterior a D P L j) e.symm).to_iff.trans
    (Sheet.exterior_iff hL hw h j)

lemma agree_slab (hL : ∀ i j, 1 ≤ L i j) {x y : Background a D P L} (j : J)
    {f g : I → E D J P → E D J P} (hf : Describes x.val f) (hg : Describes y.val g) :
    x⁻¹*y ∈ Exterior a D P L j ↔
      ∀ᶠ i in cofinite, ∀ z ∈ slab D P j (L i j), f i z = g i z := by
  rw [ext_rep hL]
  change (∀ᶠ i in cofinite, ∀ z ∈ slab D P j (L i j), raw (x.val⁻¹*y.val) i z = z) ↔ _
  apply eventually_congr
  filter_upwards [raw_mul x.val⁻¹ y.val,raw_inv x.val,hf,hg] with i hi hj hk hl
  apply forall_congr'
  intro z
  apply forall_congr'
  intro _
  rw [hi,Pi.mul_apply,Equiv.Perm.mul_apply,hj,Pi.inv_apply,← hk z,← hl z]
  exact (raw x.val i).symm_apply_eq.trans eq_comm

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

abbrev model (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (L : I → J → ℝ) :=
  seamed a (cuts D P L)

theorem whole_sheet (hL : ∀ i j, 1 ≤ L i j) {x y : (model a D P L).Plot n} (j : J)
    {f g : I → Point n → E D J P → E D J P}
    (hf : Represents (fun t => (x.val t).val) f) (hg : Represents (fun t => (y.val t).val) g) :
    Physical (exterior a (fun i => slab D P j (L i j))) x y ↔
      ∀ᶠ i in cofinite, ∀ t, ∀ z ∈ slab D P j (L i j), f i t z = g i t z := by
  have : Nonempty (Point n) := ⟨last n⟩
  rw [Slit.exterior_iff,Medium.project_eq,← all_parameters]
  apply forall_congr'
  intro t
  rw [QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq]
  exact agree_slab hL (x:=x.val t) (y:=y.val t) j (hf t) (hg t)

theorem uniform_periodic (x : (model a D P L).Plot n)
    {f : I → Point n → E D J P → E D J P} (hf : Represents (fun t => (x.val t).val) f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in cofinite, ∀ t, ∀ z v, (z,v) ∈ cuts D P L i →
      ∀ y, dist y z < ε → f i t (y+v) = f i t y + v :=
  hf.paired (fun t => (x.val t).property)

end HaefligerThurston.ThinArray.Slit.Reserved
