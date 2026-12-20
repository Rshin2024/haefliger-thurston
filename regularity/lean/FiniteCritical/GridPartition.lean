import FiniteCritical.GridBump
import FiniteCritical.OverlapGrid

/-! # A Whitney partition with uniform constants

Order the bumps, and at each center multiply the bump by the complementary
bumps of its earlier neighbors. Only finitely many neighbors occur, so this
gives a global smooth function with explicit quantitative bounds. The finite
ordered-product identity at the active centers proves the partition property.
-/

noncomputable section
namespace Critical.GridBuild

open Set Metric Critical.Overlap

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
variable {I : Type*} {O : Set X} {r : ℕ}

namespace Profile

variable (P : Profile X r) (C : Covering I O) (N : Net X)

/-- The uniform derivative constant depends only on the profile, order, and
size of the fixed net. -/
def scaleConstant (P : Profile X r) (N : Net X) : ℝ :=
  max 5 (((2:ℝ)^r * P.factor) ^ (N.nodes.card + 1))

theorem five_le : 5 ≤ P.scaleConstant N := le_max_left _ _

section Ordered
variable [LinearOrder I]

/-- The remaining fraction of the bump after all earlier neighbors have taken
their shares. -/
def weight (i : I) (x : X) : ℝ :=
  P.bump C i x * ∏ j ∈ C.neighbors N i with j < i, (1 - P.bump C j x)

theorem weight_nonneg (i : I) (x : X) : 0 ≤ P.weight C N i x :=
  mul_nonneg (P.bump_range C i x).1
    (Finset.prod_nonneg fun j _ => sub_nonneg.mpr (P.bump_range C j x).2)

theorem weight_support (i : I) : tsupport (P.weight C N i) ⊆ C.small i :=
  tsupport_mul_subset_left.trans (P.bump_support C i)

theorem weight_bounds (i : I) :
    Bounds r (C.side i) (P.scaleConstant N) (P.weight C N i) := by
  let s := (C.neighbors N i).filter (fun j => j < i)
  have hprod := Bounds.prod s (fun j x => 1 - P.bump C j x) (C.side_pos i)
    (fun j hj => P.neighbor_bounds C i j
      ((C.mem_neighbors N i j).mp (Finset.mem_filter.mp hj).1))
  apply ((P.self_bounds C i).mul hprod (C.side_pos i)).raise (C.side_pos i)
  have hcard : s.card ≤ N.nodes.card :=
    (Finset.card_filter_le _ _).trans (C.card_neighbors N i)
  have hfac : 1 ≤ (2:ℝ)^r * P.factor :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) P.factor_one_le
  refine le_trans ?_ (le_max_right _ _)
  rw [← pow_succ']
  exact pow_le_pow_right₀ hfac (Nat.succ_le_succ hcard)

private theorem weight_active (x : X) (i : I) (hi : i ∈ C.active N x) :
    P.weight C N i x =
      P.bump C i x * ∏ j ∈ C.active N x with j < i, (1 - P.bump C j x) := by
  have hx := C.small_subset_big i ((C.mem_active N x i).mp hi)
  unfold weight
  congr 1
  symm
  apply Finset.prod_subset
  · intro j hj
    obtain ⟨hj, hji⟩ := Finset.mem_filter.mp hj
    have hxj := C.small_subset_big j ((C.mem_active N x j).mp hj)
    exact Finset.mem_filter.mpr ⟨(C.mem_neighbors N i j).mpr ⟨x,hx,hxj⟩, hji⟩
  · intro j hj hn
    have hxj : x ∉ C.small j := fun h => hn (Finset.mem_filter.mpr
      ⟨(C.mem_active N x j).mpr h, (Finset.mem_filter.mp hj).2⟩)
    rw [P.bump_zero C hxj, sub_zero]

theorem unity (x : X) (hx : x ∈ O) :
    ∑ i ∈ C.active N x, P.weight C N i x = 1 := by
  obtain ⟨i, hi⟩ := C.covers x hx
  have him : i ∈ C.active N x := (C.mem_active N x i).mpr
    (mem_closedBall.mpr (by linarith [C.positive i]))
  have hz : ∏ j ∈ C.active N x, (1 - P.bump C j x) = 0 :=
    Finset.prod_eq_zero him (sub_eq_zero.mpr (P.bump_one C hi).symm)
  rw [Finset.prod_one_sub_ordered] at hz
  exact (Finset.sum_congr rfl (P.weight_active C N x)).trans (sub_eq_zero.mp hz).symm

end Ordered

/-- The grid in the format used by the overlap and fragment estimates. -/
def grid [Nontrivial X] [ProperSpace X] (hO : O ⊆ closedBall (0 : X) 1) :
    Critical.Overlap.Grid I O r N.nodes.card (P.scaleConstant N) := by
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  exact {
    small := C.small
    big := C.big
    side := C.side
    ρ := P.weight C N
    active := C.active N
    constant := (by norm_num : (1:ℝ) ≤ 5).trans (P.five_le N)
    positive := C.side_pos
    bounded := fun i => (C.side_le hO i).trans
      ((by norm_num : (1:ℝ) ≤ 5).trans (P.five_le N))
    largeFinite := C.large_finite hO
    membership := C.mem_active N
    count := C.card_active N
    inside := C.small_subset
    depth_le := fun i _ hx => (C.depth_small hx).2.trans
      (mul_le_mul_of_nonneg_right (P.five_le N) (C.side_pos i).le)
    room := C.room
    nonneg := P.weight_nonneg C N
    support := P.weight_support C N
    unity := P.unity C N
    regular := fun i => (P.weight_bounds C N i).smooth
    scaled := fun i => (P.weight_bounds C N i).estimate }

end Profile
end Critical.GridBuild
