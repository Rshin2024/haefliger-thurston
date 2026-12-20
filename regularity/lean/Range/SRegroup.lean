import Range.TFacet

/-! Regroup facet contributions by their target without adding further signs. -/

noncomputable section
namespace HTRange.S
open scoped Classical

section
variable {I : Type} (D : I → Type) [∀ i, AddCommGroup (D i)]

/-- Include one entry in the dependent family with all other components zero. -/
def sendTo (i : I) (x : D i) (j : I) : D j :=
  if h : i = j then h ▸ x else 0

@[simp] theorem sendTo_self (i : I) (x : D i) : sendTo D i x i = x := by
  simp [sendTo]

theorem sendTo_ne (i : I) (x : D i) (j : I) (h : i ≠ j) : sendTo D i x j = 0 :=
  dite_eq_right h

theorem sum_sendTo [Fintype I] {G : Type} [AddCommGroup G] (F : ∀ i, D i →+ G)
    (i : I) (x : D i) : (∑ j, F j (sendTo D i x j)) = F i x := by
  rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i), sendTo_self]
  intro j _ hji
  rw [sendTo_ne D i x j hji.symm, map_zero]

end

variable {p B : ℕ} (hB : 0 < B) (D : Cell p B p → Type) [∀ t, AddCommGroup (D t)]
  (x : ∀ (s : Cell p B (p+1)) (i : Fin (p+2)), D (s.facet hB i))

def collect (t : Cell p B p) : D t :=
  ∑ s : Cell p B (p+1), ∑ i : Fin (p+2), sendTo D (s.facet hB i) (x s i) t

theorem sum_collect {G : Type} [AddCommGroup G] (F : ∀ t, D t →+ G) :
    (∑ t, F t (collect hB D x t)) =
      ∑ s : Cell p B (p+1), ∑ i : Fin (p+2), F (s.facet hB i) (x s i) := by
  simp only [collect, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_sendTo D F (s.facet hB i) (x s i)

theorem collect_mem (K : ∀ t, AddSubgroup (D t))
    (h : ∀ s i, x s i ∈ K (s.facet hB i)) (t : Cell p B p) :
    collect hB D x t ∈ K t := by
  refine AddSubgroup.sum_mem _ fun s _ => AddSubgroup.sum_mem _ fun i _ => ?_
  by_cases hst : s.facet hB i = t
  · subst t
    rw [sendTo_self]
    exact h s i
  · rw [sendTo_ne D _ _ _ hst]
    exact (K t).zero_mem

end HTRange.S
