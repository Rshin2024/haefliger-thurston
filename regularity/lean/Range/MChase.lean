import Range.Base

/-!
# Horizontal lifting in a family of reduced chain models

Successively correcting the two boundaries costs one degree at each
horizontal step. Vanishing in lower degrees therefore suffices to lift
a horizontal image which happens to be a vertical cycle.
-/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear

/-- Exact horizontal rows, including the augmented column at index zero. -/
structure Rows (R : ℕ → Model) where
  h : ∀ a, (R (a+1)).A →+ (R a).A
  grade : ∀ {a m} {x : (R (a+1)).A}, x ∈ (R (a+1)).grade m → h a x ∈ (R a).grade m
  commute : ∀ {a} (x : (R (a+1)).A), h a ((R (a+1)).d x) = (R a).d (h a x)
  sq : ∀ {a} (x : (R (a+2)).A), h a (h (a+1) x) = 0
  exact : ∀ {a m} {x : (R (a+1)).A}, x ∈ (R (a+1)).grade m → h a x = 0 →
    ∃ y ∈ (R (a+2)).grade m, h (a+1) y = x
  onto : ∀ {m} {x : (R 0).A}, x ∈ (R 0).grade m → ∃ y ∈ (R 1).grade m, h 0 y = x

namespace Rows
variable {R : ℕ → Model} (C : Rows R)

theorem lift {p a : ℕ} (low : ∀ i j : ℕ, j < p → Fill (R (i+1)) j)
    {x : (R (a+1)).A} (hx : x ∈ (R (a+1)).grade p) (hc : C.h a ((R (a+1)).d x) = 0) :
    ∃ v ∈ (R (a+1)).complex.cycles p, C.h a v = C.h a x := by
  induction p generalizing a with
  | zero =>
    have he : x = 0 := by rwa [Model.grade_zero,AddSubgroup.mem_bot] at hx
    exact ⟨0,AddSubgroup.zero_mem _,congrArg _ he.symm⟩
  | succ p ih =>
    obtain ⟨y,hy,he⟩ := C.exact (Model.d_grade hx) hc
    have hcy : C.h (a+1) ((R (a+2)).d y) = 0 := by
      rw [C.commute,he,Model.d_sq]
    obtain ⟨u,hu,eq⟩ := ih (fun i j hj => low i j (Nat.lt_succ_of_lt hj)) hy hcy
    obtain ⟨w,hw,hd⟩ := ((R (a+2)).complex.vanishes p).mp
      (low (a+1) p p.lt_succ_self) hu
    change (R (a+2)).d w = u at hd
    refine ⟨x - C.h (a+1) w,⟨AddSubgroup.sub_mem _ hx (C.grade hw),?_⟩,?_⟩
    · change (R (a+1)).d (x - C.h (a+1) w) = 0
      rw [map_sub,← C.commute,hd,eq,he,sub_self]
    · rw [map_sub,C.sq,sub_zero]


theorem fill_augmented (C : Rows R) {p : ℕ}
    (low : ∀ i j : ℕ, j ≤ p → Fill (R (i+1)) j) : Fill (R 0) p := by
  apply ((R 0).complex.vanishes p).mpr
  intro z hz
  obtain ⟨x,hx,he⟩ := C.onto (m := p) hz.1
  have hc : C.h 0 ((R 1).d x) = 0 := by
    rw [C.commute,he]
    exact hz.2
  obtain ⟨v,hv,eq⟩ := C.lift (fun i j hj => low i j hj.le) hx hc
  obtain ⟨w,hw,hd⟩ := ((R 1).complex.vanishes p).mp (low 0 p le_rfl) hv
  exact ⟨C.h 0 w,C.grade hw,(C.commute w).symm.trans
    ((congrArg (C.h 0) hd).trans (eq.trans he))⟩

end Rows

end HTRange
