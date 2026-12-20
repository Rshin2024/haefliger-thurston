import ThinArraySheet

/-!
# From identity on a selected open sheet to a uniform collar

Continuity fixes the endpoints. Outside either endpoint, one prescribed
period translation sends points in a common collar back to the selected
sheet. Periodicity of the displacement then forces pointwise identity.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Sheet
open Filter Set Metric Real

variable {I D J P : Type} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup D] [NormedAddCommGroup P]
  {a : Weight I} {L : I → J → ℝ} {j : J} {l ε : ℝ}

lemma closure_slab (hl : 1 ≤ l) {x : E D J P} (hx : |x.2.1 j| ≤ l) :
    x ∈ closure (slab D P j l) := by
  rw [Metric.mem_closure_iff]
  intro ε he
  let t := min (ε/2) (1/2)
  have ht : 0 < t := lt_min (by linarith) (by norm_num)
  have h₁ : t ≤ ε/2 := min_le_left .. 
  have h₂ : t ≤ 1/2 := min_le_right ..
  rcases le_total 0 (x.2.1 j) with hp|hp
  · refine ⟨x + step D P j (-t),?_,by rw [step_dist,abs_neg,abs_of_pos ht]; linarith⟩
    change |(x + step D P j (-t)).2.1 j| < l
    rw [step_apply,abs_lt]
    constructor <;> linarith [le_abs_self (x.2.1 j)]
  · refine ⟨x + step D P j t,?_,by rw [step_dist,abs_of_pos ht]; linarith⟩
    change |(x + step D P j t).2.1 j| < l
    rw [step_apply,abs_lt]
    constructor <;> linarith [neg_le_abs (x.2.1 j)]

omit [Fintype J] in
lemma endpoints (h : ∀ i j, 1 ≤ L i j) (i : I) (x : E D J P) (j : J) :
    (x + step D P j (L i j - x.2.1 j),step D P j (-2*L i j)) ∈ cuts D P L i ∧
    (x + step D P j (-L i j - x.2.1 j),step D P j (2*L i j)) ∈ cuts D P L i := by
  constructor
  · refine ⟨j,0,-1,?_,?_⟩
    · simp only [step_apply,Int.cast_zero,mul_zero,zero_add,one_mul,add_sub_cancel,
        sub_self,abs_zero]
      linarith [h i j]
    · simp
  · refine ⟨j,-1,1,?_,?_⟩
    · rw [step_apply,add_sub_cancel,Int.cast_neg,Int.cast_one,
        show -L i j - (2*(-1)+1)*L i j = 0 by ring,abs_zero]
      linarith [h i j]
    · simp

theorem across (h : ∀ i j, 1 ≤ L i j) {i : I} {g : Equiv.Perm (E D J P)}
    (hg : Continuous g) (ha : ∀ x ∈ slab D P j (L i j), g x = x)
    (hc : ∀ p v, (p,v) ∈ cuts D P L i → ∀ z, dist z p < ε → g (z+v) = g z + v)
    {x y : E D J P} (hy : y ∈ slab D P j (L i j)) (hd : dist x y < min ε 1) :
    g x = x := by
  obtain ⟨e₁,e₂⟩ := lt_min_iff.mp hd
  obtain ⟨a₁,a₂⟩ := abs_lt.mp ((coord_dist _ _ j).trans_lt e₁)
  obtain ⟨b₁,b₂⟩ := abs_lt.mp ((coord_dist _ _ j).trans_lt e₂)
  obtain ⟨c₁,c₂⟩ := abs_lt.mp (show |y.2.1 j| < L i j from hy)
  by_cases hx : |x.2.1 j| ≤ L i j
  · exact (show EqOn g id _ from ha).closure hg continuous_id (closure_slab (h i j) hx)
  obtain ⟨u,v⟩ := endpoints (D:=D) (P:=P) h i x j
  rw [abs_le] at hx
  by_cases q : L i j < x.2.1 j
  · have e := hc _ _ u x (by rw [step_dist,abs_lt];constructor <;> linarith)
    have hm : x + step D P j (-2*L i j) ∈ slab D P j (L i j) := by
      unfold slab
      rw [Set.mem_ofPred_eq]
      rw [step_apply,abs_lt]
      constructor <;> linarith [h i j]
    rw [ha _ hm] at e
    exact (add_right_cancel e).symm
  · have q' : x.2.1 j < -L i j := lt_of_not_ge (fun e => hx ⟨e,not_lt.mp q⟩)
    have e := hc _ _ v x (by rw [step_dist,abs_lt];constructor <;> linarith)
    have hm : x + step D P j (2*L i j) ∈ slab D P j (L i j) := by
      unfold slab
      rw [Set.mem_ofPred_eq]
      rw [step_apply,abs_lt]
      constructor <;> linarith [h i j]
    rw [ha _ hm] at e
    exact (add_right_cancel e).symm

end HaefligerThurston.ThinArray.Sheet
