import PrefixFrequencies
/-!
# Real finite-band fields as a direct product of their frequency pairs
-/
noncomputable section
namespace HaefligerThurston.Prefix.Frequencies
open Smooth Phase Torus Graded Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℝ}

abbrev Family (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℝ) := ∀ i : Index ι L, ↥(Piece i)

def collect (y : Family ι L) : Torus.Field ι := ∑ i, (y i).val

lemma collect_cube (y : Family ι L) : Cube L (collect y) :=
  (AllFields ι L).sum_mem fun i _ => (y i).property.1

lemma collect_modes (y : Family ι L) (i : Index ι L) (j : ι) (k : ι → ℤ)
    (hk : k ∈ i.val) : modes (collect y) j k = modes (y i).val j k := by
  rw [collect,modes_sum _ (fun a => (y a).val)
    (fun a _ => (y a).property.1.smooth.continuous),sum_eq_single_of_mem i (mem_univ i)]
  intro a _ ha
  exact (y a).property.2 j k (fun e => ha (unique e hk))

lemma collect_shift {v : Space ι} (y : Family ι L)
    (h : ∀ i, Torus.Invariant v (y i).val) : Torus.Invariant v (collect y) := by
  intro x
  rw [collect,Finset.sum_apply,Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h i x

def parts (hl : 0≤L) (F : Torus.Field ι) : Family ι L :=
  fun i => ⟨_,isolate_mem hl i F⟩

lemma parts_collect (hl : 0≤L) (y : Family ι L) : parts hl (collect y) = y := by
  funext i
  apply Subtype.ext
  apply (isolate_cube hl i (collect y)).toRegular.ext (y i).property.1.toRegular
  intro j k
  rw [isolate_modes]
  split
  next h => exact collect_modes y i j k h
  next h => exact ((y i).property.2 j k h).symm

lemma collect_parts (hl : 0≤L) {F : Torus.Field ι} (hf : Cube L F) :
    collect (parts hl F) = F := by
  apply (collect_cube _).toRegular.ext hf.toRegular
  intro j k
  by_cases h : k ∈ box ι L
  · let i := locator L k h
    have hi : k ∈ i.val := (orbit_iff i k).mpr rfl
    rw [collect_modes _ i j k hi]
    change modes (isolate i F) j k = _
    rw [isolate_modes,ite_eq_left hi]
  · have hk := lt_of_not_ge (mt (box_iff hl).mpr h)
    rw [(collect_cube _).vanish j k hk,hf.vanish j k hk]

def split (ι : Type) [Fintype ι] [DecidableEq ι] (hl : 0≤L) :
    ↥(AllFields ι L) ≃+ Family ι L where
  toFun x := parts hl x.val
  invFun y := ⟨collect y,collect_cube y⟩
  left_inv x := Subtype.ext (collect_parts hl x.property)
  right_inv y := parts_collect hl y
  map_add' x y := by
    funext i
    exact Subtype.ext (isolate_add i x.property.smooth.continuous y.property.smooth.continuous)

lemma same_orbit (y : Family ι L) {i : Index ι L} {k : ι → ℤ} (hk : k ∈ i.val) :
    ∀ j : ι, modes (collect y) j k = modes (y i).val j k := fun j => collect_modes y i j k hk

lemma independent {t H h R : ℝ} {N a : ℕ} (hl : 0≤L) (ht : 0≤t) (hr : 0≤R) (y : Family ι L)
    (u : ∀ i j, Witness.Cut t H h R N a (modes (y i).val j)) (j : ι) :
    Witness.Cut t H h R N a (modes (collect y) j) := by
  have e (k : ι → ℤ) : modes (collect y) j k = 0 ∨
      ∃ i, modes (collect y) j k = modes (y i).val j k := by
    by_cases hk : k ∈ box ι L
    · exact Or.inr ⟨locator L k hk,collect_modes y _ j k ((orbit_iff _ _).mpr rfl)⟩
    · exact Or.inl ((collect_cube y).vanish j k (lt_of_not_ge (mt (box_iff hl).mpr hk)))
  refine ⟨fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩
  · rcases e k with h|⟨i,h⟩
    · rw [h,norm_zero];exact hr
    · rw [h];exact (u i j).1 k
  · rcases e k with h|⟨i,h⟩
    · rw [h,norm_zero];positivity
    · rw [h];exact (u i j).2.1 k hk
  · rcases e k with h|⟨i,h⟩
    · exact h
    · rw [h];exact (u i j).2.2 k hk

lemma isolate_cut {t H h R : ℝ} {N a : ℕ} (ht : 0≤t) (hr : 0≤R)
    {F : Torus.Field ι} (i : Index ι L) (j : ι)
    (u : Witness.Cut t H h R N a (modes F j)) :
    Witness.Cut t H h R N a (modes (isolate i F) j) := by
  refine ⟨fun k => ?_,fun k hk => ?_,fun k hk => ?_⟩ <;> rw [isolate_modes] <;> split
  · exact u.1 k
  · rw [norm_zero];exact hr
  · exact u.2.1 k hk
  · rw [norm_zero];positivity
  · exact u.2.2 k hk
  · rfl

end HaefligerThurston.Prefix.Frequencies
