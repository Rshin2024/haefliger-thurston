import Range.SCount
import Range.SBottom

/-! # Interior incidence and the surviving lower simplex -/
noncomputable section
namespace HTRange.S
open FiniteOrderTools.Refinement.Tuples
open scoped Classical

variable {p B : ℕ}

private theorem sum_exchange {X Y : Type} [Fintype X] [Fintype Y] (M : ℕ)
    (f : ∀ m : ℕ, (Fin p → Fin (B^m)) → X → Y → ℤ) :
    (∑ m ∈ Finset.range M, ∑ x, ∑ s, ∑ i, f m x s i) =
    ∑ s, ∑ i, ∑ m ∈ Finset.range M, ∑ x, f m x s i := by
  calc
    _ = ∑ m ∈ Finset.range M, ∑ s, ∑ x, ∑ i, f m x s i :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ s, ∑ m ∈ Finset.range M, ∑ x, ∑ i, f m x s i := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro s _
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range M)]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm


theorem incidence_word (hp : 0 < p) (hB : 2 ≤ B) (t : Cell p B p) (a : Addr p)
    (ht : ¬ Outside B (List.ofFn (vertices t a))) :
    incidence (show 0 < B by omega) t a =
      coeff (List.ofFn (vertices t a)) (Q B p) := by
  have hb : 0 < B := by omega
  let V := vertices t a
  have low : ∃ u ∈ List.ofFn V, u.1 < (V 0).1 + 1 :=
    ⟨V 0,List.mem_ofFn.mpr ⟨0,rfl⟩,Nat.lt_succ_self _⟩
  rw [← cut hp hB _ ht _ low]
  simp only [tile_apply,map_sum,coeff_boundary_W_expand B p hb]
  symm
  rw [sum_exchange]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
  rw [← facet_count hb s i t a ht]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => ?_
  by_cases h : Hit B s.V i (vertices t a) (origin m x)
  · rw [ite_eq_left h]
    unfold Hit at h
    exact ite_eq_left h
  · rw [ite_eq_right h]
    unfold Hit at h
    exact ite_eq_right h

end HTRange.S
