import HigherRealJetChart
import WeightedCEBandComplex

/-! Identifying support subspaces of the ambient Laurent model with
the independent Laurent Lie algebras already used for jet powers. -/

noncomputable section
namespace HaefligerThurston.WeightedJets
open Module WeightedCE WeightedCE.Grading Sharp
open Sharp.Laurent

variable {A R : Type} [CommRing A] [Algebra ℚ A] [DecidableEq R] [Fintype R]
    {B : Chart R A} {I : Ideal A} {S : Submodule ℚ (R → A)}

abbrev TotalCoeff (R A : Type) [CommRing A] [Algebra ℚ A] :=
  ↥(⊤ : Submodule ℚ (R → A))

def series (B : Chart R A) : Total B →ₗ[ℚ] ℤ →₀ TotalCoeff R A := LinearMap.id

lemma series_coeff (B : Chart R A) (v : Total B) (a : R) (n : ℤ) :
    (series B v n).val a = (entries B v a).coeff n := by
  induction v using fields_induction B with
  | zero => simp
  | add x y h k =>
    rw [map_add,Finsupp.add_apply,Submodule.coe_add,Pi.add_apply,h,k,map_add,
      Pi.add_apply,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]
  | one m x =>
    rw [entries_atom]
    change ((Finsupp.single m (⟨x,Submodule.mem_top⟩ : TotalCoeff R A)) n).val a =
      (Finsupp.single m (x a) : ℤ →₀ A) n
    by_cases h : n=m
    · subst n;simp
    · rw [Finsupp.single_eq_of_ne h,Finsupp.single_eq_of_ne h];rfl

lemma local_iff (B : Chart R A) (I : Ideal A) (v : Total B) :
    v ∈ localFields B I ↔ ∀ n, (series B v n).val ∈ Jets.fields R I := by
  constructor
  · intro h n a
    rw [series_coeff]
    exact (seriesIdeal_iff I _).mp (h a) n
  · intro h a
    exact (seriesIdeal_iff I _).mpr fun n => (series_coeff B v a n) ▸ h n a

variable (s : Region B S)

def incl : GradedMap (grading s) (weights B) :=
  Sharp.Laurent.compare (unrestricted B) s le_top

def projection (S : Submodule ℚ (R → A)) : (R → A) →ₗ[ℚ] S :=
  S.projectionOnto S.exists_isCompl.choose S.exists_isCompl.choose_spec

omit [DecidableEq R] [Fintype R] in
lemma projection_apply (v : S) : projection S v.val = v :=
  Submodule.projectionOnto_apply_left _ _

def trim : Total B →ₗ[ℚ] Laurent s :=
  Finsupp.mapRange.linearMap ((projection S).comp (⊤ : Submodule ℚ (R → A)).subtype)

lemma trim_atom (n : ℤ) (x : R → A) :
    trim s (atom B n x) = pure s n (projection S x) := by
  change Finsupp.mapRange.linearMap ((projection S).comp (⊤ : Submodule ℚ (R → A)).subtype)
    (Finsupp.single n (⟨x,Submodule.mem_top⟩ : TotalCoeff R A)) = _
  rw [Finsupp.mapRange.linearMap_apply,Finsupp.mapRange_single]
  rfl

lemma incl_pure (n : ℤ) (x : S) : (incl s).f (pure s n x) = atom B n x.val :=
  inc_pure _ _ _ _ _

lemma trim_incl (v : Laurent s) : trim s ((incl s).f v) = v := by
  induction v using Sharp.Laurent.induction s with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k]
  | one n x => rw [incl_pure,trim_atom,projection_apply]

lemma trim_lower {r : ℤ} {v : Total B} (hv : v ∈ (weights B).lower r) :
    trim s v ∈ (grading s).lower r := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨n,hn,⟨w,rfl⟩⟩ := h
    change trim s (atom B n w.val) ∈ (grading s).lower r
    rw [trim_atom]
    exact Submodule.subset_span ⟨n,hn,⟨_,rfl⟩⟩
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul _ _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h

lemma trim_mask (N : ℤ) (v : Total B) :
    trim s ((weights B).mask N v) = (grading s).mask N (trim s v) := by
  induction v using Sharp.Laurent.induction (unrestricted B) with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,map_add]
  | one n x =>
    have h := mask_pure N (⟨n,atom B n x.val,atom_pure _ _ _⟩ : Slot (weights B))
    have k := mask_pure N (⟨n,pure s n (projection S x.val),⟨_,rfl⟩⟩ : Slot (grading s))
    change trim s ((weights B).mask N (atom B n x.val)) = (grading s).mask N (trim s (atom B n x.val))
    dsimp only at h k
    rw [h,trim_atom,k]
    split <;> simp [trim_atom]

lemma trim_band {a N : ℤ} {k : ℕ} {v : E (Total B)}
    (hv : v ∈ (weights B).band a N k) :
    ExteriorAlgebra.map (trim s) v ∈ (grading s).band a N k := by
  rw [band_eq] at hv ⊢
  refine map_mem _ ?_ hv
  rintro _ ⟨x,hx,rfl⟩
  exact ⟨trim s x,trim_lower s hx,(trim_mask s N x).symm⟩

variable (r : Region B (Jets.fields R I))

lemma incl_land (x : Laurent r) : (incl r).f x ∈ localFields B I := by
  induction x using Sharp.Laurent.induction r with
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | one n v =>
    rw [incl_pure]
    intro a
    rw [entries_atom]
    exact term_mem I (v.property a) _

lemma incl_trim {x : Total B} (hx : x ∈ localFields B I) : (incl r).f (trim r x) = x := by
  have he := (local_iff B I x).mp hx
  apply (show Function.Injective (series B) from fun _ _ h => h)
  apply Finsupp.ext
  intro n
  change (Finsupp.mapRange.linearMap (Submodule.inclusion (le_top : Jets.fields R I ≤ ⊤))
    (Finsupp.mapRange.linearMap ((projection (Jets.fields R I)).comp
      (⊤ : Submodule ℚ (R → A)).subtype) (series B x))) n = _
  simp only [Finsupp.mapRange.linearMap_apply,Finsupp.mapRange_apply,LinearMap.comp_apply,
    Submodule.subtype_apply]
  exact Subtype.ext (congrArg (fun v : Jets.fields R I => v.val) (projection_apply (⟨_,he n⟩ : Jets.fields R I)))

end HaefligerThurston.WeightedJets
