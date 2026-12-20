import TransportCore.PlaceComplexMap

/-!
# Relating a single degree of free chains to the assembly model

The embedding has an explicit degree projection as left inverse. It
identifies the ordinary alternating boundary with the ambient direct
sum boundary.
-/

noncomputable section
namespace FiniteOrderTools.Placement.Linear.Model
open Refinement FreeAbelianGroup Finsupp

variable {M : Model} {n : ℕ}

abbrev C (M : Model) (n : ℕ) := M.obj n →₀ ℤ

def basis (x : M.obj n) : M.C n := Finsupp.single x 1

def insert (M : Model) (n : ℕ) : M.C n →ₗ[ℤ] M.A :=
  linearCombination ℤ (fun x => gen x)

lemma insert_basis (x : M.obj n) : M.insert n (basis x) = gen x := by
  rw [insert,basis,linearCombination_single,one_smul]

def extract (M : Model) (n : ℕ) : M.A →+ M.C n :=
  Model.extend (fun m x => if e : m = n then basis (M:=M) (e ▸ x) else 0)

lemma extract_gen (x : M.obj n) : M.extract n (gen x) = basis x := by
  rw [extract,extend_gen,dite_eq_left rfl]

lemma extract_insert (v : M.C n) : M.extract n (M.insert n v) = v := by
  apply AffinePlot.on_support ((M.extract n).toIntLinearMap.comp (M.insert n)) LinearMap.id v
  intro x _
  change M.extract n (M.insert n (basis x)) = basis x
  rw [insert_basis,extract_gen]

lemma insert_injective (M : Model) (n : ℕ) : Function.Injective (M.insert n) :=
  Function.LeftInverse.injective (g:=M.extract n) extract_insert

lemma insert_block (v : M.C n) : M.insert n v ∈ M.block n := by
  have he : v = ∑ x ∈ v.support, v x • basis x := by
    simp only [basis,smul_single,smul_eq_mul,mul_one]
    exact v.sum_single.symm
  rw [he,map_sum]
  apply AddSubgroup.sum_mem
  intro x _
  rw [map_zsmul,insert_basis]
  exact AddSubgroup.zsmul_mem _ (gen_mem x) _

lemma insert_extract {z : M.A} (h : z ∈ M.block n) : M.insert n (M.extract n z) = z := by
  apply eq_of_span (f:=(M.insert n).toAddMonoidHom.comp (M.extract n)) (g:=AddMonoidHom.id _) _ h
  rintro _ ⟨x,rfl⟩
  change M.insert n (M.extract n (gen x)) = gen x
  rw [extract_gen,insert_basis]

def bd (M : Model) (n : ℕ) : M.C (n+1) →ₗ[ℤ] M.C n :=
  linearCombination ℤ (fun x => ∑ j : Fin (n+2), (-1:ℤ)^j.val • basis (M.pull x j.succAbove))

lemma bd_basis (x : M.obj (n+1)) :
    M.bd n (basis x) = ∑ j : Fin (n+2), (-1:ℤ)^j.val • basis (M.pull x j.succAbove) := by
  rw [bd,basis,linearCombination_single,one_smul]

lemma insert_bd (v : M.C (n+1)) : M.insert n (M.bd n v) = M.d (M.insert (n+1) v) := by
  apply AffinePlot.on_support ((M.insert n).comp (M.bd n)) (M.d.toIntLinearMap.comp (M.insert (n+1))) v
  intro x _
  change M.insert n (M.bd n (basis x)) = M.d (M.insert (n+1) (basis x))
  rw [bd_basis,insert_basis,d_succ]
  simp only [map_sum,map_zsmul,insert_basis]

def Exact (M : Model) (n : ℕ) :=
  ∀ v : M.C (n+1), M.bd n v = 0 → ∃ u : M.C (n+2), M.bd (n+1) u = v

lemma exact_reduced (h : M.Exact n) : Subsingleton (M.complex.H (n+1)) := by
  apply (M.complex.vanishes _).mpr
  intro z hz
  have he := insert_extract (M.grade_le _ hz.1)
  have hd : M.d z = 0 := hz.2
  have hc : M.bd n (M.extract (n+1) z) = 0 := by
    apply M.insert_injective n
    rw [insert_bd,he,hd,map_zero]
  obtain ⟨u,hu⟩ := h _ hc
  refine ⟨M.clean (M.insert (n+2) u),clean_block (insert_block _),?_⟩
  change M.d _ = _
  rw [← clean_d,← insert_bd,hu,he,clean_grade hz.1]

end FiniteOrderTools.Placement.Linear.Model
