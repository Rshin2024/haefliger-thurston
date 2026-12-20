import Disproof.GReverse

/-!
# Recovering the first two transport degrees in every dimension

Each free coordinate provides a degree of acyclicity even when the starting
bound on fully marked rectangles is zero. This supplies the lower range for
reversing the cuts once. The resulting first transport degree supplies the
lower range for a second pass.
-/
noncomputable section
namespace HTFamily.Reverse
open FiniteOrderTools Strip
open FiniteTransport FiniteTransport.Box

variable {n : ℕ} [FiniteDirect.Regularity]

private lemma weak_range (j : ℕ) (A : Finset (Fin n)) (hA : A.card + j = n)
    (l u : Fin n → ℝ) (h : ∀ i, l i < u i) :
    Acyclic (obj (walls l u A)) j := by
  induction j generalizing A l u with
  | zero =>
    intro p hp
    omega
  | succ j ih =>
    have c : A.card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_notMem_of_card_lt_card c
    let D : Slab n := ⟨l, u, h, r, A, hr⟩
    change Acyclic (obj (walls D.l D.u D.walls)) _
    rw [← D.same]
    apply D.step (Box.free D) _ (D.lt D.r)
    intro a b hab
    rw [D.closed, Nat.succ_sub_one]
    have he : (insert D.r D.walls).card + j = n := by
      rw [Finset.card_insert_of_notMem D.free]
      change A.card + 1 + j = n
      omega
    exact ih _ he _ _ (D.updated_lt a b hab)

private lemma recover_walls {q : ℕ}
    (low : ∀ j (A : Finset (Fin n)), A.card + j = n →
      ∀ l u : Fin n → ℝ, (∀ i, l i < u i) → Acyclic (obj (walls l u A)) (q+j))
    (h : Acyclic (obj (unitRegion n)) (n+q+1)) :
    Acyclic (obj (walls (fun _ : Fin n => -1) (fun _ => 1) Finset.univ)) (q+1) := by
  let l : Fin n → ℝ := fun _ => -1
  let u : Fin n → ℝ := fun _ => 1
  have hu : ∀ i, l i < u i := fun _ => neg_lt_self zero_lt_one
  have empty : walls l u ∅ = unitRegion n := by
    refine region_eq rfl ?_
    ext x
    simp [walls, unitRegion]
  rw [← empty, Nat.add_comm n q] at h
  have mark (A : Finset (Fin n)) (j : ℕ) (hc : A.card + j = n) :
      Acyclic (obj (walls l u A)) (q+j+1) := by
    induction A using Finset.induction_on generalizing j with
    | empty =>
      have hj : j = n := by simpa using hc
      subst j
      exact h
    | @insert r A hr ih =>
      let D : Slab n := ⟨l, u, hu, r, A, hr⟩
      have lower : D.BothEnds (q+j) := by
        intro a b hab
        rw [D.closed]
        exact low j _ hc _ _ (D.updated_lt a b hab)
      have count : A.card + (j+1) = n := by
        rw [Finset.card_insert_of_notMem hr] at hc
        omega
      have hf := ih (j+1) count
      change Acyclic (obj (walls D.l D.u D.walls)) (q+j+2) at hf
      rw [← D.same] at hf
      have hm := HTNegative.Reverse.reverse_step D (D.lt D.r) lower hf
      rw [D.closed] at hm
      simpa using hm
  exact mark Finset.univ 0 (by simp)

theorem transport_one_of_free (h : Acyclic (obj (unitRegion n)) (n+1)) :
    CategoryTheory.Limits.IsZero
      ((FiniteTransport.simplicial n).homology (ModuleCat.of ℤ ℤ) 1) := by
  have full := recover_walls (n := n) (q := 0)
    (fun j A hA l u hu => by simpa only [zero_add] using weak_range j A hA l u hu) h
  let win := wallWindow (fun _ : Fin n => -1) (fun _ => 1)
    (fun _ => neg_lt_self zero_lt_one)
  exact ((transports n).acyclic_iff 1).mp
    (HTNegative.Reverse.transports_acyclic win full) 1 (by decide) le_rfl

theorem transport_of_free_direct (h : Acyclic (obj (unitRegion n)) (n+2)) :
    CategoryTheory.Limits.IsZero
      ((FiniteTransport.simplicial n).homology (ModuleCat.of ℤ ℤ) 2) := by
  have h₁ := transport_one_of_free (n := n) (h.mono (by omega))
  have full := recover_walls (n := n) (q := 1) (walls_fill (Box.last n h₁) Box.free) h
  exact HTNegative.Reverse.transport_exact _ _ (fun _ => neg_lt_self zero_lt_one) full

end HTFamily.Reverse
