import SlitCellRegions

/-!
# Periodicity on every translated collar of a slit diagram

A seam in one reserved direction misses every translate of every
open component interval in that direction. In particular the two
endpoint collars of the distinguished sheet are among these seams.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Cells
open Rapid Set Filter Real AffinePlot
open ThinArray.Sheet (E slab cuts step)

variable {I D J P K O : Type} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup D] [NormedAddCommGroup P]
  {a : Weight I} {L : I → J → ℝ} {n : ℕ} (R : Cells I K J)

def Bounded : Prop := ∀ k i j, |R.center k i j| + R.width k i j ≤ 1

def seams (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P] (L : I → J → ℝ)
    (i : I) : Set (E D J P × E D J P) :=
  {p | ∃ j, ∃ m : ℤ, (∀ k, ∀ r : ℤ,
      R.width k i j ≤ |p.1.2.1 j + 2*L i j*r - R.center k i j|) ∧
    p.2 = step D P j (2*L i j*m)}

omit [Fintype J] in
lemma guards (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P] (L : I → J → ℝ) :
    R.Guards (R.seams D P L) := by
  rintro i z v ⟨j,m,he,hv⟩ k
  refine ⟨⟨j,?_⟩,⟨j,?_⟩⟩
  · simpa using he k 0
  · change v = _ at hv
    rw [hv,Sheet.step_apply]
    exact he k m

omit [Fintype J] [DecidableEq J] [NormedAddCommGroup D] [NormedAddCommGroup P] in
lemma coord_bound (h : R.Bounded) {k : K} {i : I} {z : E D J P} (hz : R.Open k i z) (j : J) :
    |z.2.1 j| < 1 := by
  have e := abs_add_le (z.2.1 j - R.center k i j) (R.center k i j)
  rw [sub_add_cancel] at e
  linarith [h k i j,hz j]

omit [Fintype J] [DecidableEq J] [NormedAddCommGroup D] [NormedAddCommGroup P] in
lemma contained (h : R.Bounded) (D P : Type) (hL : ∀ i j, 1 ≤ L i j) (f : O → J) :
    R.Contained (fun k i => slab D P (f k) (L i (f k))) :=
  fun _ _ _ hz _ => (R.coord_bound h hz _).trans_le (hL _ _)

omit [Fintype J] in
lemma contains (h : R.Bounded) (D P : Type) [NormedAddCommGroup D] [NormedAddCommGroup P]
    (hL : ∀ i j, 1 ≤ L i j) (i : I) : cuts D P L i ⊆ R.seams D P L i := by
  rintro ⟨z,v⟩ ⟨j,m,k,hz,hv⟩
  refine ⟨j,k,?_,hv⟩
  intro l r
  have he : 1 ≤ |z.2.1 j + 2*L i j*r| := by
    apply Sheet.away (m+r) (hL i j)
    rw [Int.cast_add]
    convert hz using 2
    ring
  have hx := abs_add_le (z.2.1 j + 2*L i j*r - R.center l i j) (R.center l i j)
  rw [sub_add_cancel] at hx
  change R.width l i j ≤ |z.2.1 j + 2*L i j*r - R.center l i j|
  linarith [h l i j]

variable [NormedSpace ℝ D] [NormedSpace ℝ P]

lemma background (h : R.Bounded) (hL : ∀ i j, 1 ≤ L i j) (a : Weight I) :
    periodic a (R.seams D P L) ≤ Sheet.Background a D P L := by
  intro g hg
  obtain ⟨w,x,hx,rfl⟩ := ambient_out g
  obtain ⟨ε,hε,he⟩ := (periodic_iff hx).mp hg
  apply (periodic_iff hx).mpr
  exact ⟨ε,hε,he.mono fun i hi p v hp => hi p v (R.contains h D P hL i hp)⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

abbrev model (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (L : I → J → ℝ) :=
  seamed a (R.seams D P L)

theorem whole_sheet (h : R.Bounded) (hL : ∀ i j, 1 ≤ L i j)
    {x y : (R.model a D P L).Plot n} (j : J)
    {f g : I → Point n → E D J P → E D J P}
    (hf : Represents (fun t => (x.val t).val) f) (hg : Represents (fun t => (y.val t).val) g) :
    Physical (exterior a (fun i => slab D P j (L i j))) x y ↔
      ∀ᶠ i in cofinite, ∀ t, ∀ z ∈ slab D P j (L i j), f i t z = g i t z := by
  have : Nonempty (Point n) := ⟨last n⟩
  rw [Slit.exterior_iff,Medium.project_eq,← all_parameters]
  apply forall_congr'
  intro t
  rw [QuotientGroup.mk'_apply,QuotientGroup.mk'_apply,QuotientGroup.eq]
  let F := Subgroup.inclusion (R.background (D:=D) (P:=P) h hL a)
  exact Reserved.agree_slab hL (x:=F (x.val t)) (y:=F (y.val t)) j (hf t) (hg t)

theorem uniform_periodic (x : (R.model a D P L).Plot n)
    {f : I → Point n → E D J P → E D J P} (hf : Represents (fun t => (x.val t).val) f) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in cofinite, ∀ t, ∀ z v, (z,v) ∈ R.seams D P L i →
      ∀ y, dist y z < ε → f i t (y+v) = f i t y + v :=
  hf.paired (fun t => (x.val t).property)

end HaefligerThurston.ThinArray.Slit.Cells
