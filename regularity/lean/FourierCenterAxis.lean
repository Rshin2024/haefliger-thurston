import FourierCenterWidth
/-!
# A frequency attached to a nonzero real orbit component

An orbit is the unordered pair {k,-k}. Either representative has the
same translation symmetries. The selection below depends only on the
orbit and is fixed before any test, allowance or clock is supplied.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Prefix.Phase Wall Wall.Tuples Finset
open scoped RealInnerProductSpace ComplexConjugate
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {m N : ℕ}
  {S : Set (Space ι)} {i : Key ι H m}

lemma exists_mode (i : Key ι H m) : ∃ k : ι → ℤ, k ∈ i.val := by
  obtain ⟨a,h⟩ := i
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp h
  exact ⟨k,Finset.mem_insert_self _ _⟩

def mode (i : Key ι H m) : ι → ℤ := (exists_mode i).choose

lemma mode_mem (i : Key ι H m) : mode i ∈ i.val := (exists_mode i).choose_spec

lemma mode_norm (i : Key ι H m) : ‖mode i‖ ≤ Stage.topRadius H m :=
  (box_iff (zero_le_one.trans (Stage.topRadius_one H m))).mp (Frequencies.inside (mode_mem i))

lemma same_pair {j k : ι → ℤ} (hj : j ∈ i.val) (hk : k ∈ i.val) : j=k ∨ j= -k := by
  have e := (Frequencies.orbit_iff i k).mp hk
  rw [←e] at hj
  simpa only [Frequencies.orbit,Finset.mem_insert,Finset.mem_singleton] using hj

lemma same_character {j k : ι → ℤ} (hj : j ∈ i.val) (hk : k ∈ i.val)
    {v : Space ι} (h : char (freq k) v = 1) : char (freq j) v = 1 := by
  rcases same_pair hj hk with e|e
  · rw [e,h]
  · rw [e,neg_freq,Blend.char_neg,h,map_one]

lemma visible (x : Piece ι H m i) (hx : x ≠ 1) :
    ∃ j k, k ∈ i.val ∧ modes (data x) j k ≠ 0 := by
  by_contra! e
  have h : data x = 0 := by
    apply (data_cube x).toRegular.ext (Regular.zero ι)
    intro j k
    rw [modes_zero]
    by_cases hk : k ∈ i.val
    · exact e j k hk
    · exact x.toAdd.property.2 j k hk
  exact hx (congrArg Multiplicative.ofAdd (show x.toAdd=0 from Subtype.ext h))

lemma detectable (x : Piece ι H m i) (hx : x≠1) (e : InSpace S (data x))
    (v : Space ι) (hv : v ∈ S) : char (freq (mode i)) v = 1 := by
  obtain ⟨j,k,hk,h⟩ := visible x hx
  apply same_character (mode_mem i) hk
  exact mul_right_cancel₀ h ((modes_invariant (data_cube x).per (e v hv) j k).trans
    (one_mul _).symm)

lemma admissible (x : Piece ι H m i) (e : ∀ v ∈ S, char (freq (mode i)) v = 1) :
    InSpace S (data x) := by
  intro v hv
  apply invariant_of_modes (data_cube x).toRegular
  intro j k
  by_cases hk : k ∈ i.val
  · rw [same_character hk (mode_mem i) (e v hv),one_mul]
  · rw [show modes (data x) j k = 0 from x.toAdd.property.2 j k hk,mul_zero]

def axes (b : Layer ι H m) (x : b.index) := (b.axes x).image mode

lemma axes_rank (b : Layer ι H m) (x : b.index) : (axes b x).card ≤ b.size x :=
  Finset.card_image_le.trans (b.rank x)

lemma axes_norm (b : Layer ι H m) (x : b.index) (e : m≤N) :
    ∀ k ∈ axes b x, ‖k‖ ≤ nominal H.val (N+2) := by
  intro k hk
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hk
  apply (mode_norm j).trans
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (by omega)) (zero_le_one.trans H.property)

def Supports (S : Set (Space ι)) (K : Finset (ι → ℤ)) :=
  ∀ k ∈ K, ∀ v ∈ S, char (freq k) v = 1

omit [DecidableEq ι] in
lemma Supports.empty (K : Finset (ι → ℤ)) : Supports ∅ K :=
  fun _ _ _ h => False.elim h

omit [DecidableEq ι] in
lemma Supports.orthogonal {E : Submodule ℝ (Space ι)} {K : Finset (ι → ℤ)} :
    Supports (Eᗮ:Set (Space ι)) K ↔ ∀ k ∈ K, freq k ∈ E := by
  constructor
  · intro h k hk
    rw [←Submodule.orthogonal_orthogonal E,Submodule.mem_orthogonal']
    intro v hv
    by_contra e
    let w := (2*⟪freq k,v⟫)⁻¹ • v
    have a : w ∈ Eᗮ := Eᗮ.smul_mem _ hv
    have he : 2*Real.pi*⟪freq k,w⟫ = Real.pi := by
      unfold w
      rw [real_inner_smul_right];field_simp
    have h' := h k hk w a
    rw [char,he,Complex.exp_pi_mul_I] at h'
    norm_num at h'
  · intro h k hk v hv
    have e := Submodule.inner_right_of_mem_orthogonal (h k hk) hv
    simp [char,e]

end HaefligerThurston.Fourier.Center
