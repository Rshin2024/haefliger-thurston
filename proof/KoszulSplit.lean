import KoszulSteps
/-! Splitting off the finite family of translation directions in the
exterior algebra, without choosing a basis of its complement. -/
noncomputable section
namespace HaefligerThurston.Koszul.Coordinates
open ExteriorAlgebra
variable {R L I : Type} [CommRing R] [AddCommGroup L] [Module R L]
  [DecidableEq I] [Fintype I] (C : Coordinates R L I)

def rest (v : L) := v - ∑ i, C.u i v • C.e i

lemma rest_zero (i : I) (v : L) : C.u i (C.rest v) = 0 := by
  simp only [rest,map_sub,map_sum,map_smul,dual,smul_eq_mul,mul_ite,mul_zero,mul_one,
    Finset.sum_ite_eq,Finset.mem_univ,ite_true,sub_self]

def core : Submodule R (E R L) :=
  Submodule.span R {x | ∃ l : List L, (∀ z ∈ l, ∀ i, C.u i z = 0) ∧
    x = (l.map (ι R)).prod}

omit [Fintype I] in
lemma core_one : (1:E R L) ∈ C.core :=
  Submodule.subset_span ⟨[],by simp,rfl⟩

omit [Fintype I] in
lemma core_cons {u : L} (hu : ∀ i, C.u i u = 0) {v : E R L} (hv : v ∈ C.core) :
    ι R u * v ∈ C.core := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,hl,rfl⟩ := h
    refine Submodule.subset_span ⟨u::l,?_,rfl⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | h'
    · exact hu
    · exact hl z h'
  | zero => rw [mul_zero]; exact C.core.zero_mem
  | add _ _ _ _ h k => rw [mul_add];exact C.core.add_mem h k
  | smul r _ _ h => rw [mul_smul_comm];exact C.core.smul_mem r h

def normal : Submodule R (E R L) :=
  Submodule.span R {x | ∃ l : List I, ∃ v, v ∈ C.core ∧ x = C.wedge l v}

omit [Fintype I] in
lemma low_one (i : I) : C.low i 1 = 0 := CliffordAlgebra.contractLeft_one _ (C.u i)

omit [Fintype I] in
lemma intro_wedge {v : E R L} (hv : v ∈ C.core) (l : List I) :
    C.wedge l v ∈ C.normal :=
  Submodule.subset_span ⟨l,v,hv,rfl⟩

omit [Fintype I] in
lemma up_mem (i : I) {v : E R L} (hv : v ∈ C.normal) : C.up i v ∈ C.normal := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,x,hx,rfl⟩ := h
    rw [←wedge_cons]
    exact C.intro_wedge hx _
  | zero => rw [map_zero]; exact C.normal.zero_mem
  | add _ _ _ _ h k => rw [map_add];exact C.normal.add_mem h k
  | smul a _ _ h => rw [map_smul];exact C.normal.smul_mem a h

omit [Fintype I] in
lemma left_wedge {u : L} (hu : ∀ i, C.u i u = 0)
    {v : E R L} (hv : v ∈ C.core) (l : List I) :
    ι R u * C.wedge l v ∈ C.normal := by
  induction l with
  | nil =>
    simpa [wedge] using C.intro_wedge (C.core_cons hu hv) []
  | cons i l ih =>
    rw [wedge_cons]
    change ι R u * (ι R (C.e i) * _) ∈ C.normal
    rw [← mul_assoc, eq_neg_of_add_eq_zero_left (ι_add_mul_swap u (C.e i)),neg_mul,mul_assoc]
    exact C.normal.neg_mem (C.up_mem i ih)

lemma left_mem (u : L) {v : E R L} (hv : v ∈ C.normal) :
    ι R u * v ∈ C.normal := by
  have hold : ι R (C.rest u) * v ∈ C.normal := by
    induction hv using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨l,x,hx,rfl⟩ := h
      exact C.left_wedge (fun i => C.rest_zero i u) hx l
    | zero => rw [mul_zero];exact C.normal.zero_mem
    | add _ _ _ _ h k => rw [mul_add];exact C.normal.add_mem h k
    | smul r _ _ h => rw [mul_smul_comm];exact C.normal.smul_mem r h
  have e : u = C.rest u + ∑ i, C.u i u • C.e i := (sub_add_cancel ..).symm
  rw [e,map_add,add_mul,map_sum,Finset.sum_mul]
  refine C.normal.add_mem hold (C.normal.sum_mem ?_)
  intro i _
  rw [map_smul,smul_mul_assoc]
  exact C.normal.smul_mem _ (C.up_mem i hv)

theorem normal_all (x : E R L) : x ∈ C.normal := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h : (1:E R L) ∈ C.normal := by simpa [wedge] using C.intro_wedge C.core_one []
    simpa only [Algebra.smul_def,mul_one] using C.normal.smul_mem r h
  | add x y h k => exact C.normal.add_mem h k
  | ι_mul v u hv => exact C.left_mem u hv

omit [Fintype I] in
lemma core_low {v : E R L} (hv : v ∈ C.core) (i : I) : C.low i v = 0 := by
  induction hv using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨l,h,rfl⟩ := h
    induction l with
    | nil => exact C.low_one i
    | cons u l ih =>
      rw [List.map_cons,List.prod_cons,low_cons, h _ (List.mem_cons_self ..), zero_smul,
          ih (fun z hz => h z (List.mem_cons_of_mem _ hz)),mul_zero,sub_zero]
  | zero => exact map_zero _
  | add _ _ _ _ h k => rw [map_add,h,k,add_zero]
  | smul r _ _ h => rw [map_smul,h,smul_zero]

end HaefligerThurston.Koszul.Coordinates
