import FiniteDirect.StripAffine

/-! Affine readings along arbitrary position selections and on a missing side. -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools FiniteOrderTools.AffinePlot

variable {p k j : ℕ}

/-- Send the missing vertex to one of the other vertices. -/
def sideMap (c j : Fin (p+1)) (i : Fin (p+1)) : Fin (p+1) :=
  if i = c then j else i

theorem sideMap_fix (c j : Fin (p+1)) (i : Fin (p+1)) (hi : i ≠ c) :
    sideMap c j i = i := ite_eq_right hi

theorem sideMap_miss (c j : Fin (p+1)) (hne : j ≠ c) :
    ¬Function.Surjective (sideMap c j) := by
  intro hs
  obtain ⟨i, hi⟩ := hs c
  by_cases he : i = c
  · rw [sideMap, ite_eq_left he] at hi
    exact hne hi
  · exact he ((sideMap_fix c j i he).symm.trans hi)

/-- A zero barycentric weight makes the corresponding vertex immaterial. -/
theorem bary_skip (t : Point p) (c : Fin (p+1)) (hm : t.val c = 0)
    (u : Fin (p+1) → Fin (p+1)) (hu : ∀ i, i ≠ c → u i = i) :
    bary (corner ∘ u) t = t := by
  refine Eq.trans ?_ (bary_identity t)
  apply Subtype.ext
  change mix (fun i => (corner (u i)).val) t.val = mix (fun i => (corner i).val) t.val
  rw [mix_apply, mix_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = c
  · subst i
    rw [hm, zero_smul, zero_smul]
  · rw [hu i hi]

variable {X : Strip.Obj} (f : Strip.Affine X)

/-- The vertex map may repeat entries or skip several at once. -/
theorem affine_read_pull (v : Fin (k+1) → Point p) (q : X.simplex p)
    (u : Fin (j+1) → Fin (k+1)) :
    X.pull u (f.read v q) = f.read (v ∘ u) q := by
  rw [← f.vertex, f.comp]
  simp only [Function.comp_apply, bary_corner]
  rfl

theorem affine_read_fixed (v : Fin (k+1) → Point p) (c : Fin (p+1))
    (hm : ∀ i, (v i).val c = 0) (u : Fin (p+1) → Fin (p+1))
    (hu : ∀ i, i ≠ c → u i = i) (q : X.simplex p) :
    f.read v (X.pull u q) = f.read v q := by
  rw [← f.vertex, f.comp]
  have hv : (fun i => bary (corner ∘ u) (v i)) = v :=
    funext fun i => bary_skip (v i) c (hm i) u hu
  rw [hv]

theorem affine_read_side (v : Fin (k+1) → Point p) (c : Fin (p+1))
    (hm : ∀ i, (v i).val c = 0) (u : Fin (p+1) → Fin (p+1))
    (hu : ∀ i, i ≠ c → u i = i) {q₁ q₂ : X.simplex p}
    (he : X.pull u q₁ = X.pull u q₂) : f.read v q₁ = f.read v q₂ := by
  rw [← affine_read_fixed f v c hm u hu q₁, he, affine_read_fixed f v c hm u hu q₂]

end HTRange.S
