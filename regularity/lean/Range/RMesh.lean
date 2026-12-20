import Range.PFlag
import FiniteDirect.AffinePlotTight

/-! # One dyadic parameter mesh for all flags

Subdividing after putting the vertices in the common ambient simplex keeps
the face equations literal. The chains here are raw augmented words. -/

noncomputable section
namespace HTRange.R

open FiniteOrderTools FiniteOrderTools.AffinePlot Refinement.Tuples
open FiniteOrderTools.AffinePlot.Stairs (Built Narrow StairPath)

variable {n h p B : ℕ}

private def Mask (P : Fin (n+1) → Prop) (l : List (Point n)) : Prop :=
  ∀ x ∈ l, ∀ i, x.val i ≠ 0 → P i

private lemma mask_step {P : Fin (n+1) → Prop} {l : List (Point n)}
    (hm : Mask P l) {s : List (Point n × Point n)} (hs : StairPath l s) :
    Mask P (s.map Stairs.middle) := by
  obtain ⟨u, x, v, rfl, hp⟩ := hs
  intro y hy i hne
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
  obtain ⟨ha, hb⟩ := hp.mem hz
  have h₁ : z.1 ∈ u ++ x :: v := by
    rcases List.mem_append.mp ha with h | h
    · exact List.mem_append.mpr (.inl h)
    · exact List.mem_append.mpr (.inr (List.mem_cons.mpr (.inl (List.mem_singleton.mp h))))
  have h₂ : z.2 ∈ u ++ x :: v := List.mem_append.mpr (.inr hb)
  by_contra hn
  have e₁ := not_ne_iff.mp (mt (hm z.1 h₁ i) hn)
  have e₂ := not_ne_iff.mp (mt (hm z.2 h₂ i) hn)
  exact hne (by simp [Stairs.middle, midpoint_apply, e₁, e₂])

private lemma masked_step {P : Fin (n+1) → Prop} {l : List (Point n)} {δ : ℝ}
    (hl : Narrow h δ l) (hm : Mask P l) :
    Built word (fun s => Narrow h (1/2*δ) s ∧ Mask P s) (2^h)
      (Stairs.step n (word l)) := by
  cases l with
  | nil => have := hl.1; simp at this
  | cons x xs =>
    have e : xs.length = h := Nat.succ.inj hl.1
    rw [Stairs.step, AddMonoidHom.comp_apply, Stairs.divide_cons, ← e]
    exact (Stairs.staircase_count x xs).reindex_word Stairs.middle
      (fun _ hp => ⟨Stairs.narrow_path hp (e.symm ▸ hl), mask_step hm hp⟩)

private lemma masked_mesh {P : Fin (n+1) → Prop} {l : List (Point n)}
    (hl : l.length = h+1) (hm : Mask P l) (N : ℕ) :
    Built word (fun s => Narrow h ((1/2:ℝ)^N) s ∧ Mask P s) (2^(h*N))
      (Stairs.mesh n N (word l)) := by
  induction N with
  | zero =>
    rw [pow_zero, mul_zero, pow_zero, Stairs.mesh_zero]
    exact .atom ⟨⟨hl, Stairs.standard_steps _⟩, hm⟩
  | succ N ih =>
    rw [Stairs.mesh_succ, Nat.mul_succ, pow_add (2 : ℕ), pow_succ']
    exact ih.substitute (Stairs.step n) (fun _ h => masked_step h.1 h.2)

private lemma singleton_mesh (x : Point n) (N : ℕ) :
    Stairs.mesh n N (word [x]) = word [x] := by
  induction N with
  | zero => rfl
  | succ N ih =>
    have hx : midpoint x x = x := by
      apply Subtype.ext
      funext i
      rw [midpoint_apply]
      ring
    rw [Stairs.mesh_succ, ih, Stairs.step, AddMonoidHom.comp_apply, Stairs.divide_cons]
    simp [Stairs.cuts, shuffle_cons, terminal, Stairs.middle, hx]

private lemma built_in_words {X : Type} {P : List X → Prop}
    {N : ℕ} {z : Raw X} (hz : Built word P N z) : z ∈ words P := by
  induction hz with
  | zero => exact (words P).zero_mem
  | atom h => exact word_mem h
  | neg _ ih => exact (words P).neg_mem ih
  | add _ _ ih ik => exact (words P).add_mem ih ik
  | le _ _ ih => exact ih

/-- A common subdivision depth is used on the ambient corner word of every flag. -/
def mesh (α : Flag p B h) (N : ℕ) : Raw (Point (p+1)) :=
  Stairs.mesh (p+1) N (word (List.ofFn (fun j => corner (α.dim j))))

/-- Subdivision commutes with the alternating sum of the original flag faces. -/
lemma mesh_boundary (α : Flag p B (h+1)) (N : ℕ) :
    boundary _ (mesh α N) =
      ∑ j : Fin (h+2), (-1:ℤ)^j.val • mesh (α.face j) N := by
  rw [mesh, Stairs.mesh_boundary, boundary_word, Stairs.vector_faces, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_zsmul]
  rfl

lemma mesh_singleton (α : Flag p B 0) (N : ℕ) :
    mesh α N = word [corner (α.dim 0)] := by
  rw [mesh, List.ofFn_succ]
  simpa using singleton_mesh (corner (α.dim 0)) N

/-- In degree zero the raw boundary is the augmented empty word. -/
lemma mesh_boundary_singleton (α : Flag p B 0) (N : ℕ) :
    boundary _ (mesh α N) = word [] := by
  rw [mesh_singleton, boundary_word, faces_cons, faces_nil, map_zero, sub_zero]

/-- Each occurrence has the right degree and uses only dimensions present in the
flag. The diameter estimate holds for arbitrary pairs of entries in the word. -/
lemma mesh_built (α : Flag p B h) (N : ℕ) :
    Built word (fun l : List (Point (p+1)) => l.length = h+1 ∧
      (∀ x ∈ l, ∀ i, x.val i ≠ 0 → ∃ j, α.dim j = i) ∧
      ∀ x ∈ l, ∀ y ∈ l, dist x.val y.val ≤ (h : ℝ)*(1/2)^N)
      (2^(h*N)) (mesh α N) := by
  have hm : Mask (fun i => ∃ j, α.dim j = i)
      (List.ofFn (fun j => (corner (α.dim j) : Point (p+1)))) := by
    intro x hx i hi
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
    refine ⟨j, ?_⟩
    by_contra e
    exact hi (by simp [Ne.symm e])
  apply (masked_mesh (h := h) List.length_ofFn hm N).enlarge
  rintro l ⟨⟨hl, hs⟩, hm'⟩
  refine ⟨hl, hm', ?_⟩
  have hd := Stairs.diameter hs (by positivity)
  rwa [hl, Nat.add_sub_cancel] at hd

lemma mesh_words (α : Flag p B h) (N : ℕ) :
    mesh α N ∈ words (fun l => l.length = h+1 ∧
      (∀ x ∈ l, ∀ i, x.val i ≠ 0 → ∃ j, α.dim j = i) ∧
      ∀ x ∈ l, ∀ y ∈ l, dist x.val y.val ≤ (h : ℝ)*(1/2)^N) :=
  built_in_words (mesh_built α N)

end HTRange.R
