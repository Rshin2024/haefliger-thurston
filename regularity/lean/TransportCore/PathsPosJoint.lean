import TransportCore.PathsPosBudget

/-! Uniform incidence across all stages and polynomial upper bounds. -/

noncomputable section
namespace FiniteOrderTools.Paths.Pos.Stage
open Refinement Refinement.Tuples
open scoped Classical

variable {A : Type} [AddCommGroup A] {r n R D : ℕ} {M u : ℕ → ℕ}
  {x : A} {v : Family Address A} {S : Stage A}

def localBill (i R D m : ℕ) : Budget Address
  | none => m
  | some p => if within i R m p then D else 0

lemma Mixed.local_cost (e : S.Mixed n R D M v) (i : ℕ) :
    Paid gen (S.Term i n R (M i)) (fun p => charge p.1) (localBill i R D (M i)) (v i) := by
  apply (e i).constrain
  intro p
  cases p with
  | none => exact .inl le_rfl
  | some p =>
    by_cases h : within i R (M i) p
    · left;rw [localBill,ite_eq_left h];exact le_rfl
    right
    rintro ⟨l,z⟩ ⟨q,r,_,a,_⟩
    exact ite_eq_right fun u => h (a.2 _ u)

def globalBill (R D : ℕ) := (2*R+1)*D

theorem joint (R D : ℕ) (M : ℕ → ℕ) (p : Address) (s : Finset ℕ) :
    ∑ i ∈ s, localBill i R D (M i) (some p) ≤ globalBill R D := by
  let f := fun i => localBill i R D (M i) (some p)
  let b := s ∩ window R p.1
  calc
    _ = ∑ i ∈ b, f i := by
      symm
      apply Finset.sum_subset Finset.inter_subset_left
      intro i hi g
      exact ite_eq_right fun e => g (Finset.mem_inter.mpr ⟨hi,in_window.mpr e.1.symm⟩)
    _ ≤ ∑ _ ∈ b, D := by
      apply Finset.sum_le_sum
      intro i _
      unfold f
      rw [localBill]
      split
      · exact le_rfl
      exact Nat.zero_le _
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((Finset.card_le_card Finset.inter_subset_right).trans
        (window_size R p.1))

theorem Mixed.finite_at (e : S.Mixed n R D M v) (p : Address) :
    {s : ℕ × List Address | p ∈ s.2 ∧ v s.1 s.2 ≠ 0}.Finite := by
  let t := window R p.1
  have h : (⋃ i ∈ (t : Set ℕ), {i} ×ˢ ((v i).support : Set (List Address))).Finite :=
    t.finite_toSet.biUnion fun i _ => (Set.finite_singleton i).prod (v i).support.finite_toSet
  apply h.subset
  rintro ⟨i,l⟩ ⟨hp,hl⟩
  have m := Finsupp.mem_support_iff.mpr hl
  have a : i ∈ t := in_window.mpr ((e.support i l m).2.2 p hp).1.symm
  exact Set.mem_biUnion a ⟨rfl,m⟩

theorem lift_polynomial (S : Stage A) (r D : ℕ) :
    ∃ R H J K : ℕ, ∀ (M : ℕ → ℕ) (u : ℕ → A) (x : A),
      (∀ i, Terms (S.item i (r+1)) (M i) (u i)) → S.raw u = initial x →
      Terms (S.face 0 r) D x → S.d x=0 →
      ∃ (y : Family Address A) (N : ℕ → ℕ),
        S.boundary y = seed x ∧ erase y = u ∧ S.Mixed (r+1) R H N y ∧
        (∀ p s, ∑ i ∈ s, localBill i R H (N i) (some p) ≤ globalBill R H) ∧
        ∀ k B, (∀ i, Near J k i → M i ≤ B) → N k ≤ (B+2)^K := by
  obtain ⟨J,K,h⟩ := S.cost_poly r D
  refine ⟨S.reachCost r,S.hitCost r D,J,K,?_⟩
  intro M u x a b c d
  obtain ⟨y,e,f,g⟩ := S.positioned a b c d
  exact ⟨_,_,f,g,e,joint _ _ _,h M⟩

end FiniteOrderTools.Paths.Pos.Stage
