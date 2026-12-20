import WeightedCEDegree

/-!
# Support of the cutoff defect and its correction

For a linear cutoff f, a polynomial–polynomial bracket error may remain.
We only use that the error is outer and that mixed brackets are exact.
The source and target Lie algebras need not be equal.
-/

namespace HaefligerThurston.WeightedCE
noncomputable section
open ExteriorAlgebra

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
variable {B : Submodule ℚ L} {I O : Submodule ℚ M} {k j p q : ℕ}

def sep (I O : Submodule ℚ M) (p q : ℕ) := W I p * marked O q

def filt (I O : Submodule ℚ M) (k j : ℕ) : Submodule ℚ (E M) :=
  Submodule.span ℚ { z | ∃ p q : ℕ, 1 ≤ p ∧ p+q+1 = k ∧ q < j ∧
                    ∃ u ∈ W I p, ∃ v ∈ marked O q, z = u*v }

lemma filt_mul {u v : E M} (hp : 1 ≤ p) (hk : p+q+1 = k) (hj : q < j)
    (hu : u ∈ W I p) (hv : v ∈ marked O q) : u*v ∈ filt I O k j :=
  Submodule.subset_span ⟨p,q,hp,hk,hj,u,hu,v,hv,rfl⟩

lemma filt_sep {z : E M} (hp : 1 ≤ p) (hk : p+q+1 = k) (hj : q < j)
    (hz : z ∈ sep I O p q) : z ∈ filt I O k j := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · exact fun _ hu _ hv => filt_mul hp hk hj hu hv
  · exact fun _ _ ha hb => Submodule.add_mem _ ha hb

lemma filt_zero : filt I O k 0 = ⊥ := by
  apply le_bot_iff.mp
  apply Submodule.span_le.mpr
  rintro z ⟨p,q,_,_,hq,_⟩
  omega

lemma filt_mono {r : ℕ} (h : j ≤ r) : filt I O k j ≤ filt I O k r := by
  apply Submodule.span_le.mpr
  rintro z ⟨p,q,hp,hk,hq,u,hu,v,hv,rfl⟩
  exact filt_mul hp hk (lt_of_lt_of_le hq h) hu hv

lemma filt_map {A : Type} [AddCommGroup A] [Module ℚ A] {T : Submodule ℚ A}
    (f : E M →ₗ[ℚ] A) {z : E M} (hz : z ∈ filt I O k j)
    (h : ∀ p q : ℕ, 1 ≤ p → p+q+1 = k → q < j →
        ∀ u ∈ W I p, ∀ v ∈ marked O q, f (u*v) ∈ T) : f z ∈ T := by
  refine show z ∈ T.comap f from Submodule.span_le.mpr ?_ hz
  rintro z ⟨p,q,hp,hk,hq,u,hu,v,hv,rfl⟩
  exact h p q hp hk hq u hu v hv

def err (f : L →ₗ[ℚ] M) (x y : L) := ⁅f x, f y⁆ - f ⁅x,y⁆

def defect (f : L →ₗ[ℚ] M) : E L →ₗ[ℚ] E M :=
  d ∘ₗ (ExteriorAlgebra.map f).toLinearMap - (ExteriorAlgebra.map f).toLinearMap ∘ₗ d

variable (f : L →ₗ[ℚ] M)
local notation "π" => ExteriorAlgebra.map f

lemma defect_apply (u : E L) : defect f u = d (π u) - π (d u) := rfl

lemma d_defect (u : E L) : d (defect f u) = -defect f (d u) := by
  rw [defect_apply,map_sub,d_sq,defect_apply,d_sq,map_zero,sub_zero,zero_sub]

def actErr (x : L) (u : E L) := act (f x) (π u) - π (act x u)

lemma actErr_cons (x y : L) (u : E L) : actErr f x (ι ℚ y * u) =
    ι ℚ (err f x y) * π u + ι ℚ (f y) * actErr f x u := by
  unfold actErr err
  simp only [map_mul, map_apply_ι, act_cons, map_add, map_sub, sub_mul, mul_sub]
  abel

lemma actErr_add (x : L) (u v : E L) : actErr f x (u+v) = actErr f x u + actErr f x v := by
  simp only [actErr,map_add]
  abel

lemma defect_cons (x : L) (u : E L) : defect f (ι ℚ x * u) =
    actErr f x u - ι ℚ (f x) * defect f u := by
  simp only [defect_apply,map_mul,map_apply_ι,d_cons,map_sub,actErr,mul_sub]
  abel

lemma actErr_zero (x : L) (h : ∀ y, err f x y = 0) (u : E L) :
    actErr f x u = 0 := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r => simp [actErr]
  | add u v hu hv => rw [actErr_add,hu,hv,add_zero]
  | ι_mul u y hu => rw [actErr_cons,h,map_zero,zero_mul,hu,mul_zero,add_zero]

lemma defect_inner (h : ∀ x ∈ B, ∀ y, err f x y = 0) {u : E L} (hu : u ∈ W B p) :
    defect f u = 0 := by
  induction hu using W_induction with
  | scalar r => simp [defect_apply]
  | add _ _ _ _ _ ha hb => rw [map_add,ha,hb,add_zero]
  | cons _ x _ hx _ ih => rw [defect_cons,actErr_zero f x (h x hx),ih,mul_zero,sub_zero]

lemma defect_degree1 {u : E L} (hu : u ∈ W ⊤ 1) : defect f u = 0 := by
  rw [W_one] at hu
  obtain ⟨x,_,rfl⟩ := hu
  simp [defect_apply]

lemma actErr_outer (h : ∀ x y, err f x y ∈ O) (x : L) {u : E L} (hu : u ∈ W ⊤ (q+1)) :
    actErr f x u ∈ marked O q := by
  induction q generalizing u with
  | zero =>
    rw [W_one] at hu
    obtain ⟨y,_,rfl⟩ := hu
    rw [marked_zero]
    simpa [actErr,err] using single_mem (h x y)
  | succ q ih =>
    refine W_succ_induction hu ?_ ?_
    · intro y _ z hz
      rw [actErr_cons]
      exact Submodule.add_mem _ (mark_mem (h x y) (map_mem f (fun _ _ => Submodule.mem_top) hz))
        (prefix_mark _ (ih hz))
    · intro _ _ ha hb; rw [actErr_add]; exact Submodule.add_mem _ ha hb

lemma defect_outer (h : ∀ x y, err f x y ∈ O) {u : E L} (hu : u ∈ W ⊤ (q+2)) :
    defect f u ∈ marked O q := by
  induction q generalizing u with
  | zero =>
    refine W_succ_induction hu ?_ ?_
    · intro y _ z hz
      rw [defect_cons,defect_degree1 f hz,mul_zero,sub_zero]
      exact actErr_outer f h y hz
    · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb
  | succ q ih =>
    refine W_succ_induction hu ?_ ?_
    · intro y _ z hz
      rw [defect_cons]
      exact Submodule.sub_mem _ (actErr_outer f h y hz) (prefix_mark _ (ih hz))
    · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

theorem defect_separated (hO : ∀ x y, err f x y ∈ O) (hB : ∀ x ∈ B, ∀ y, err f x y = 0)
    (hI : ∀ x ∈ B, f x ∈ I) {u : E L} (hu : u ∈ marked B k) :
    defect f u ∈ filt I O k k := by
  refine mark_induction hu ?_ ?_
  · intro x hx z hz
    rw [defect_cons,actErr_zero f x (hB x hx),zero_sub]
    apply Submodule.neg_mem
    match k with
    | 0 =>
      rw [W_zero] at hz
      obtain ⟨r,rfl⟩ := Submodule.mem_one.mp hz
      simp [defect_apply]
    | 1 => rw [defect_degree1 f hz,mul_zero]; exact Submodule.zero_mem _
    | q+2 =>
      exact filt_mul (by decide : 1 ≤ 1) (by omega) (by omega)
        (single_mem (hI x hx)) (defect_outer f hO hz)
  · intro _ _ ha hb; rw [map_add]; exact Submodule.add_mem _ ha hb

def corrected (J : E M →ₗ[ℚ] E M) : E L →ₗ[ℚ] E M :=
  (π).toLinearMap - J ∘ₗ defect f

variable (J : E M →ₗ[ℚ] E M)

theorem corrected_chain (hO : ∀ x y, err f x y ∈ O) (hB : ∀ x ∈ B, ∀ y, err f x y = 0)
    (hI : ∀ x ∈ B, f x ∈ I)
    (hJ : ∀ z ∈ filt I O k k, d (J z) + J (d z) = z)
    {u : E L} (hu : u ∈ marked B k) : d (corrected f J u) = corrected f J (d u) := by
  have e := hJ _ (defect_separated f hO hB hI hu)
  rw [d_defect,map_neg,defect_apply f u] at e
  change d (π u - J (defect f u)) = π (d u) - J (defect f (d u))
  rw [map_sub,defect_apply f u]
  rw [← sub_eq_zero, show d (π u) - d (J (d (π u) - π (d u))) -
         (π (d u) - J (defect f (d u))) =
       (d (π u) - π (d u)) - (d (J (d (π u) - π (d u))) + -J (defect f (d u))) by abel,
       e,sub_self]

theorem corrected_inner (hB : ∀ x ∈ B, ∀ y, err f x y = 0)
    {u : E L} (hu : u ∈ W B p) : corrected f J u = π u := by
  change π u - J (defect f u) = π u
  rw [defect_inner f hB hu,map_zero,sub_zero]

end
end HaefligerThurston.WeightedCE
