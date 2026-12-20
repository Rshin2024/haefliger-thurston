import Audit.Realization

/-! # Zero coordinates and survival of the identity edge

The sum of squared barycentric coordinates is continuous on the exact
quotient used by the question. At a vertex it is one. At an edge midpoint
it is one half, even if its arrow is an identity.
-/
noncomputable section
namespace RegularityProfile.Audit

variable {k n : ℕ}

theorem inserted_zero (i : V (k+1)) (t : Δ k) :
    (stdSimplex.map i.succAbove t).val i = 0 := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val i = 0
  simp [FunOnFinite.linearMap_apply_apply]

theorem inserted_kept (i : V (k+1)) (t : Δ k) (j : V k) :
    (stdSimplex.map i.succAbove t).val (i.succAbove j) = t.val j := by
  change FunOnFinite.linearMap ℝ ℝ i.succAbove t.val (i.succAbove j) = t.val j
  simp [FunOnFinite.linearMap_apply_apply, Finset.sum_filter]

/-- Every coordinate-zero condition cuts out exactly one copy of the lower simplex. -/
theorem zero_iff_face (i : V (k+1)) (t : Δ (k+1)) :
    t.val i = 0 ↔ ∃! s : Δ k, stdSimplex.map i.succAbove s = t := by
  constructor
  · intro h
    have ht := t.property.2
    rw [Fin.sum_univ_succAbove _ i, h, zero_add] at ht
    let s : Δ k := ⟨fun j => t.val (i.succAbove j), fun j => t.property.1 _, ht⟩
    refine ⟨s, ?_, ?_⟩
    · apply Subtype.ext
      funext j
      cases j using Fin.succAboveCases i with
      | x => exact (inserted_zero i s).trans h.symm
      | p j => exact inserted_kept i s j
    · intro u hu
      apply Subtype.ext
      funext j
      exact (inserted_kept i u j).symm.trans
        (congrArg (fun v : Δ (k+1) => v.val (i.succAbove j)) hu)
  · rintro ⟨s,rfl,_⟩
    exact inserted_zero i s

variable {N : ℕ → Type} (d : ∀ k, V (k+1) → N (k+1) → N k)

theorem fatCell_delete (i : V (k+1)) (t : Δ (k+1)) (a : N (k+1)) (h : t.val i = 0) :
    ∃ s : Δ k, fatCell d (k+1) (t,a) = fatCell d k (s,d k i a) ∧
      ∀ j, s.val j = t.val (i.succAbove j) := by
  obtain ⟨s,rfl,_⟩ := (zero_iff_face i t).mp h
  exact ⟨s, fatCell_glue d i s a, fun j => (inserted_kept i s j).symm⟩

variable [∀ j, TopologicalSpace (N j)]

def squareWeights (N : ℕ → Type) [∀ j, TopologicalSpace (N j)] (k : ℕ) :
    C(Δ k × N k,ℝ) where
  toFun z := ∑ j : V k, z.1.val j ^ 2
  continuous_toFun :=
    continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp (continuous_subtype_val.comp continuous_fst)).pow 2

theorem squareWeights_faces : FitsFaces d (squareWeights N) := by
  intro j i t a
  change (∑ l : V (j+1), (stdSimplex.map i.succAbove t).val l ^ 2) =
    ∑ l : V j, t.val l ^ 2
  rw [Fin.sum_univ_succAbove _ i, inserted_zero]
  simp only [inserted_kept, zero_pow (by decide : (2:ℕ) ≠ 0), zero_add]

def squareMass : C(Quot (Face d),ℝ) := fatDesc d (squareWeights N) (squareWeights_faces d)

theorem squareMass_cell (t : Δ k) (a : N k) :
    squareMass d (fatCell d k (t,a)) = ∑ i : V k, t.val i ^ 2 := rfl

def halfEdge : Δ 1 :=
  ⟨fun _ => (1:ℝ)/2, fun _ => by norm_num, by rw [Fin.sum_univ_two]; norm_num⟩

theorem squareMass_half (a : N 1) :
    squareMass d (fatCell d 1 (halfEdge,a)) = 1/2 := by
  rw [squareMass_cell, Fin.sum_univ_two]
  norm_num [halfEdge]

theorem squareMass_vertex (a : N 0) :
    squareMass d (fatCell d 0 (stdSimplex.vertex 0,a)) = 1 := by
  rw [squareMass_cell, Fin.sum_univ_one]
  simp

theorem half_ne_vertex (a : N 1) (b : N 0) :
    fatCell d 1 (halfEdge,a) ≠ fatCell d 0 (stdSimplex.vertex 0,b) := by
  intro h
  have he := congrArg (squareMass d) h
  rw [squareMass_half, squareMass_vertex] at he
  norm_num at he

/-- Every label here is the identity matrix. -/
def linearUnitEdge (n : ℕ) : LinearNerve n 1 :=
  ⟨fun _ _ => 1, fun _ => rfl, fun _ _ _ => (one_mul _).symm⟩

theorem linearUnitEdge_ne (n : ℕ) :
    fatCell (linearFace n) 1 (halfEdge,linearUnitEdge n) ≠ vertex n :=
  half_ne_vertex (linearFace n) _
    ⟨fun _ _ => 1, fun _ => rfl, fun _ _ _ => (one_mul _).symm⟩

variable [Regularity]

def germUnitEdge (n : ℕ) : GermNerve n 1 :=
  ⟨(fun _ => 0, fun _ _ => identity 0),
    fun _ _ => ⟨rfl,rfl⟩, fun _ => rfl, fun _ _ _ => (origin n).property.2.2 0 0 0⟩

theorem germUnitEdge_ne (n : ℕ) :
    fatCell (germFace n) 1 (halfEdge,germUnitEdge n) ≠ (basepoint n).val.1 :=
  half_ne_vertex (germFace n) _ (origin n)

theorem normal_germUnitEdge_ne (n : ℕ) :
    normal n (fatCell (germFace n) 1 (halfEdge,germUnitEdge n)) ≠ vertex n :=
  half_ne_vertex (linearFace n) (differentiate (germUnitEdge n))
    ⟨fun _ _ => 1, fun _ => rfl, fun _ _ _ => (one_mul _).symm⟩

end RegularityProfile.Audit
