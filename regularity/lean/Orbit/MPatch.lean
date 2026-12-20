import Orbit.MData
import Disproof.MTail

/-!
# Reading a test assignment and separating a single variable slot
-/
noncomputable section
namespace HTOrbit.M
open Equiv Metric Filter Critical.Shift
open scoped Topology ContDiff

abbrev Code := ℕ → ℕ

def before (a : Code) (N : ℕ) : Code := fun j => if j < N then a j else 0
def after (a : Code) (N : ℕ) : Code := fun j => if N < j then a j else 0

def probe (a : Code) (N n : ℕ) : Code :=
  fun j => if j < N then a j else if j = N then n+1 else 0

def Tracks (a : Code) (N : ℕ) (c : ℕ → Code) : Prop :=
  ∀ n j, j < N+n+1 → c n j = probe a N n j

variable {d : Shape} {δ : ℝ} {L : Layout d δ}

namespace Tests
variable (A : Tests L)

private theorem exists_patch (a : Code) :
    ∃ g : D d, Critical.Small (d.d+1) 1 (∑' i, L.w i) g ∧
      Critical.Small (d.d+1) 1 (∑' i, L.w i) g⁻¹ ∧
      (∀ i x, x ∈ L.s i → g x = pick (A.f i) (a i) x) ∧
      (∀ x, (∀ i, x ∉ L.s i) → g x = x) :=
  glue L.disjoint (fun i => pick (A.f i) (a i)) (fun i => A.supp i (a i))
    L.summ (fun i => (A.size i (a i)).1) (fun i => (A.size i (a i)).2)

def patch (a : Code) : D d := (A.exists_patch a).choose

lemma small (a : Code) : Critical.Small (d.d+1) 1 δ (A.patch a) :=
  (A.exists_patch a).choose_spec.1.mono le_rfl (L.bound.trans (min_le_left _ _))

lemma bounded (a : Code) : ctrl 1 (A.patch a) := by
  have h := L.bound.trans (min_le_right δ 1)
  exact ⟨(A.exists_patch a).choose_spec.1.mono le_rfl h,
    (A.exists_patch a).choose_spec.2.1.mono le_rfl h⟩

lemma uniform_patch (c : ℕ → Code) : uniformD (fun i => A.patch (c i)) :=
  ⟨1,le_rfl,fun i => A.bounded (c i)⟩

lemma inside (a : Code) (i : ℕ) {x : E d} (h : x ∈ L.s i) :
    A.patch a x = pick (A.f i) (a i) x :=
  (A.exists_patch a).choose_spec.2.2.1 i x h

lemma outside (a : Code) {x : E d} (h : ∀ i, x ∉ L.s i) : A.patch a x = x :=
  (A.exists_patch a).choose_spec.2.2.2 x h

lemma stays (a : Code) (i : ℕ) {x : E d} (h : x ∈ L.s i) :
    A.patch a x ∈ L.s i := by
  rw [A.inside a i h]
  exact (A.supp i (a i)).maps h

lemma small_tail {n : ℕ} (a : Code) (ha : ∀ j, j < n → a j = 0)
    (v : ℕ → ℝ) (hv : Summable v) (h₀ : ∀ j, 0 ≤ v j)
    (h₁ : ∀ j, n ≤ j → v j = L.w j) :
    Critical.Small (d.d+1) 1 (∑' j, v j) (A.patch a) := by
  have h (j : ℕ) :
      Critical.Small (d.d+1) 1 (v j) (pick (A.f j) (a j)) ∧
      Critical.Small (d.d+1) 1 (v j) (pick (A.f j) (a j))⁻¹ := by
    rcases lt_or_ge j n with l|l
    · rw [ha j l,pick,inv_one]
      exact ⟨small_one (h₀ j),small_one (h₀ j)⟩
    rw [h₁ j l]
    exact A.size _ _
  obtain ⟨g,hg,_,hon,hoff⟩ := glue L.disjoint (fun j => pick (A.f j) (a j))
    (fun j => A.supp j (a j)) hv (fun j => (h j).1) (fun j => (h j).2)
  have he : A.patch a = g := by
    apply Perm.ext
    intro x
    by_cases hx : ∃ i, x ∈ L.s i
    · obtain ⟨i,hi⟩ := hx
      exact (A.inside a i hi).trans (hon i x hi).symm
    exact (A.outside a (not_exists.mp hx)).trans (hoff x (not_exists.mp hx)).symm
  rw [he]
  exact hg

end Tests

lemma Batch.separated (Z : Batch d δ) (a : Code) (t u : Fin d.p) (hne : t ≠ u) (x : E d) :
    (Z.A t).patch a x = x ∨ (Z.A u).patch a x = x := by
  by_cases h : ∃ j, x ∈ Z.L.s j
  · obtain ⟨j,hj⟩ := h
    rw [(Z.A t).inside a j hj,(Z.A u).inside a j hj]
    exact Z.separate _ _ hne _ _ _
  exact Or.inl ((Z.A t).outside a (not_exists.mp h))

end HTOrbit.M
