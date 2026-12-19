import PrefixJetPairProduct
/-!
# Real Fourier orbit projections and independent assembly

A real frequency is represented by the unordered finite set {k,-k}.
The zero orbit occurs exactly once. The projection preserves all the
other Fourier coefficients on its orbit, including every output component.
-/
noncomputable section
namespace HaefligerThurston.Prefix.Frequencies
open Smooth Phase Torus Graded Finset
open scoped Topology ContDiff RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {L : ℝ} {F G : Torus.Field ι}

def orbit (k : ι → ℤ) : Finset (ι → ℤ) := {k,-k}
def orbits (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℝ) :=
  (box ι L).image orbit

abbrev Index (ι : Type) [Fintype ι] [DecidableEq ι] (L : ℝ) := ↥(orbits ι L)

lemma card (ι : Type) [Fintype ι] [DecidableEq ι] (hl : 0 ≤ L) :
    (Fintype.card (Index ι L):ℝ) ≤ Graded.count ι L := by
  rw [Fintype.card_coe]
  exact (Nat.cast_le.mpr Finset.card_image_le).trans (Graded.cardinal ι hl)

omit [DecidableEq ι] in
lemma orbit_neg (k : ι → ℤ) : orbit (-k) = orbit k := by
  ext i;simp [orbit,or_comm]

lemma orbit_iff (i : Index ι L) (k : ι → ℤ) : k ∈ i.val ↔ orbit k = i.val := by
  obtain ⟨s,hs⟩ := i
  obtain ⟨m,_,rfl⟩ := Finset.mem_image.mp hs
  constructor
  · simp only [orbit,mem_insert,mem_singleton]
    rintro (rfl|rfl)
    · rfl
    · exact orbit_neg _
  · intro h;change orbit k = orbit m at h;change k ∈ orbit m
    rw [←h];simp [orbit]

lemma orbit_flip (i : Index ι L) (k : ι → ℤ) : -k ∈ i.val ↔ k ∈ i.val := by
  rw [orbit_iff,orbit_neg,orbit_iff]

def locator (L : ℝ) (k : ι → ℤ) (hk : k ∈ box ι L) : Index ι L :=
  ⟨orbit k,Finset.mem_image_of_mem _ hk⟩

lemma unique {i j : Index ι L} {k : ι → ℤ} (a : k ∈ i.val) (b : k ∈ j.val) : i = j :=
  Subtype.ext (((orbit_iff i k).mp a).symm.trans ((orbit_iff j k).mp b))

lemma inside {i : Index ι L} {k : ι → ℤ} (h : k ∈ i.val) : k ∈ box ι L := by
  obtain ⟨s,hs⟩ := i
  obtain ⟨m,hm,rfl⟩ := Finset.mem_image.mp hs
  simp only [orbit,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl
  · exact hm
  · exact box_neg.mpr hm

def filterTable (i : Index ι L) (F : Torus.Field ι) : Table ι :=
  fun j k => if k ∈ i.val then modes F j k else 0

def isolate (i : Index ι L) (F : Torus.Field ι) := synth L (filterTable i F)

lemma symmetric (i : Index ι L) (F : Torus.Field ι) : RealTable (filterTable i F) := by
  intro j k
  unfold filterTable
  by_cases hk : k ∈ i.val
  · rw [ite_eq_left hk,ite_eq_left ((orbit_flip i k).mpr hk)];exact modes_real F j k
  · rw [ite_eq_right hk,ite_eq_right (mt (orbit_flip i k).mp hk),map_zero]

lemma isolate_cube (hl : 0≤L) (i : Index ι L) (F : Torus.Field ι) :
    Cube L (isolate i F) := synth_cube hl (symmetric i F)

lemma isolate_modes (i : Index ι L) (F : Torus.Field ι) (j : ι) (k : ι → ℤ) :
    modes (isolate i F) j k = if k ∈ i.val then modes F j k else 0 := by
  rw [isolate,modes_synth (symmetric i F)]
  split
  · rfl
  next hk => exact (ite_eq_right (mt inside hk)).symm

lemma isolate_inv {v : Space ι} (i : Index ι L) (hf : Regular F) (h : Torus.Invariant v F) :
    Torus.Invariant v (isolate i F) := by
  have hr : Regular (isolate i F) := synth_regular _ _
  apply invariant_of_modes hr
  intro j k;rw [isolate_modes]
  split
  · exact modes_invariant hf.per h j k
  · rw [mul_zero]

lemma isolate_add (i : Index ι L) (hf : Continuous F) (hg : Continuous G) :
    isolate i (F+G) = isolate i F + isolate i G := by
  have a : Regular (isolate i F) := synth_regular _ _
  have b : Regular (isolate i G) := synth_regular _ _
  have c : Regular (isolate i F+isolate i G) :=
    ⟨a.smooth.add b.smooth,fun v x => congrArg₂ (· + ·) (a.per v x) (b.per v x)⟩
  apply Regular.ext (synth_regular _ _) c
  intro j k
  change modes (isolate i (F+G)) j k = _
  rw [modes_add a.smooth.continuous b.smooth.continuous,isolate_modes,isolate_modes,
    isolate_modes,modes_add hf hg]
  split <;> simp

def AllFields (ι : Type) [Fintype ι] (L : ℝ) : AddSubgroup (Torus.Field ι) where
  carrier := {F | Cube L F}
  zero_mem' := Cube.zero _ _
  add_mem' h g := cube_add h g
  neg_mem' h := by rw [←zero_sub];exact (Cube.zero _ _).sub h

def Piece (i : Index ι L) : AddSubgroup (Torus.Field ι) where
  carrier := {F | Cube L F ∧ ∀ j k, k ∉ i.val → modes F j k = 0}
  zero_mem' := ⟨Cube.zero _ _,fun j k _ => modes_zero _ _⟩
  add_mem' := by
    rintro F G ⟨u,h⟩ ⟨v,g⟩
    refine ⟨cube_add u v,fun j k hk => ?_⟩
    rw [modes_add u.smooth.continuous v.smooth.continuous,h j k hk,g j k hk,zero_add]
  neg_mem' := by
    rintro F ⟨u,h⟩
    rw [←zero_sub]
    refine ⟨(Cube.zero _ _).sub u,fun j k hk => ?_⟩
    rw [modes_sub (F:=(0:Torus.Field ι)) continuous_const u.smooth.continuous,
      modes_zero,h j k hk,sub_self]

lemma isolate_mem (hl : 0≤L) (i : Index ι L) (F : Torus.Field ι) :
    isolate i F ∈ Piece i := by
  refine ⟨isolate_cube hl i F,fun j k hk => ?_⟩
  rw [isolate_modes,ite_eq_right hk]

end HaefligerThurston.Prefix.Frequencies
