import TransportCore.PlaceAWBinary
import FirstOrder.MIndex
import FirstOrder.MMasks

/-! Splitting a duplicated cycle into its two Boolean branches. -/
noncomputable section
namespace HTFirst
open FiniteOrderTools FiniteOrderTools.Placement.Linear

private lemma linear_factors {M L : Model} (f : Model.Map M L) (g : Model.Map L L)
    (h : Model.Map M L) (e : ∀ k (x : M.obj k), g.f (f.f x) = h.f x) (z : M.A) :
    g.linear (f.linear z) = h.linear z := by
  apply Model.on_gen (f := g.linear.comp f.linear) (g := h.linear)
  intro k x
  rw [AddMonoidHom.comp_apply, Model.Map.linear_gen, Model.Map.linear_gen,
    Model.Map.linear_gen, e k x]

private theorem split_binary {M L : Model} {p : ℕ} (B : Binary L L L)
    (low : Assembly.Basis.AcyclicBelow L.complex p) (hp : 0 < p)
    (f l r : Model.Map M L)
    (hl : ∀ k (x : M.obj k), B.left.f (f.f x) = l.f x)
    (hr : ∀ k (x : M.obj k), B.right.f (f.f x) = r.f x)
    (z : M.A) (hz : z ∈ M.complex.cycles p) :
    f.linear z - l.linear z - r.linear z ∈ L.complex.bounds p := by
  cases p with
  | zero => exact (Nat.lt_irrefl _ hp).elim
  | succ j =>
    have hm : f.linear z ∈ L.grade (j+1) := f.grade hz.1
    have hd : M.d z = 0 := hz.2
    refine ⟨B.fill (f.linear z), B.fill_grade (L.grade_le _ hm), ?_⟩
    have he := B.formula low hm
    rw [f.commute, hd, map_zero, map_zero, add_zero,
      linear_factors f B.left l hl z, linear_factors f B.right r hr z] at he
    exact he

private theorem split_bits {n p : ℕ} {I J : Type} [Countable J]
    (low : Lower n p) (hp : 0 < p)
    (key : J → Bool) (full : Model.Map (X n I) (X n J))
    (part : Bool → Model.Map (X n I) (X n J))
    (kept : ∀ k (x : Arr n I k) (j : J), ((part (key j)).f x).val j = (full.f x).val j)
    (blank : ∀ k (x : Arr n I k) (j : J) (b : Bool), key j ≠ b →
      ((part b).f x).val j = idle n k)
    (z : (X n I).A) (hz : z ∈ (X n I).complex.cycles p) :
    full.linear z - (part false).linear z - (part true).linear z ∈
      (X n J).complex.bounds p := by
  let U : Set J := {j | key j = false}
  have below : Assembly.Basis.AcyclicBelow (X n J).complex p := fun j _ hj => low J j hj
  refine split_binary (binary n U) below hp full (part false) (part true) ?_ ?_ z hz
  · intro k x
    rw [binary_left]
    apply Subtype.ext
    funext j
    have e := kept k x j
    cases h : key j with
    | false =>
      rw [h] at e
      exact (mask_mem (full.f x) (show j ∈ U from h)).trans e.symm
    | true =>
      have hn : j ∉ U := by simp [U,h]
      exact (mask_out (full.f x) hn).trans (blank k x j false hn).symm
  · intro k x
    rw [binary_right]
    apply Subtype.ext
    funext j
    have e := kept k x j
    cases h : key j with
    | false =>
      have hn : j ∉ Uᶜ := by simp [U,h]
      exact (mask_out (full.f x) hn).trans (blank k x j true (by simp [h])).symm
    | true =>
      rw [h] at e
      have hm : j ∈ Uᶜ := by simp [U,h]
      exact (mask_mem (full.f x) hm).trans e.symm

/-- The reduced diagonal on two copies is a boundary in a first possible degree. -/
theorem diagonal {n p : ℕ} {J : Type} [Countable J] (low : Lower n p) (hp : 0 < p)
    (z : (X n J).A) (hz : z ∈ (X n J).complex.cycles p) :
    (double n J).linear z - (branch n J false).linear z - (branch n J true).linear z ∈
      (X n (J × Bool)).complex.bounds p := by
  refine split_bits low hp Prod.snd (double n J) (branch n J) ?_ ?_ z hz
  · rintro k x ⟨i,b⟩
    exact (branch_apply b x i).trans (double_apply x i b).symm
  · rintro k x ⟨i,t⟩ b h
    exact branch_out b x i t h

/-- The same splitting, retaining the row index in the outer factor. -/
theorem twin_diagonal {n p : ℕ} {I D : Type} [Countable I] [Countable D]
    (low : Lower n p) (hp : 0 < p)
    (z : (X n (I × D)).A) (hz : z ∈ (X n (I × D)).complex.cycles p) :
    (twin n I D).linear z - (twin_branch n I D false).linear z -
      (twin_branch n I D true).linear z ∈ (X n (I × (D × Bool))).complex.bounds p := by
  refine split_bits low hp (fun j => j.2.2) (twin n I D) (twin_branch n I D) ?_ ?_ z hz
  · rintro k x ⟨i,j,b⟩
    exact (twin_branch_apply b x i j).trans (twin_apply x i j b).symm
  · rintro k x ⟨i,j,t⟩ b h
    exact twin_branch_out b x i j t h

end HTFirst
