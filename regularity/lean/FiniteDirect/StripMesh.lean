import FiniteDirect.StripSubdivision
import FiniteDirect.AffinePlotTight

/-! A local smallness criterion for arbitrary predicates on top simplices. -/
noncomputable section
namespace FiniteOrderTools.Strip.Affine
open AffinePlot AffinePlot.Stairs Refinement.Tuples Finsupp

variable {X : Obj} {n p : ℕ} (f : Affine X)

private lemma mem_of_built (P : X.simplex n → Prop) {z : X.Ch n} {m : ℕ}
    (h : Built X.gen P m z) : z ∈ supported ℤ ℤ {x | P x} := by
  let T := supported ℤ ℤ {x | P x}
  induction h with
  | zero => exact T.zero_mem
  | atom h => exact single_mem_supported ℤ 1 h
  | neg _ ih => exact T.neg_mem ih
  | add _ _ ih ik => exact T.add_mem ih ik
  | le _ _ ih => exact ih

lemma divide_mem (x : X.simplex n) (P : X.simplex n → Prop) (k : ℕ) {δ : ℝ}
    (hk : (n:ℝ) * (1/2:ℝ)^k < δ)
    (h : ∀ v : V n → Point n, (∀ i j, dist (v i).val (v j).val < δ) → P (f.read v x)) :
    f.divide n k (X.gen x) ∈ supported ℤ ℤ {x | P x} := by
  apply mem_of_built P (m:=2^(n*k))
  rw [divide_gen]
  apply (standard_mesh n k).map
  intro l hl
  obtain ⟨v,rfl⟩ := vector_of_length l hl.1
  rw [draw_vector]
  apply Built.atom
  apply h
  intro i j
  have g := diameter hl.2 (by positivity) (v i) (List.mem_ofFn.mpr ⟨i,rfl⟩)
    (v j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
  rw [List.length_ofFn,Nat.add_sub_cancel] at g
  exact g.trans_lt hk

lemma divide_support (z : X.Ch n) (P : X.simplex n → Prop) (k : ℕ) {δ : ℝ}
    (hk : (n:ℝ) * (1/2:ℝ)^k < δ)
    (h : ∀ x ∈ z.support, ∀ v : V n → Point n,
      (∀ i j, dist (v i).val (v j).val < δ) → P (f.read v x)) :
    ∀ y ∈ (f.divide n k z).support, P y := by
  let T := supported ℤ ℤ {x | P x}
  have e : f.divide n k z ∈ T := by
    rw [Obj.expand z,map_sum]
    apply T.sum_mem
    intro x hx
    rw [map_zsmul]
    exact T.smul_mem _ (f.divide_mem x P k hk (h x hx))
  exact fun _ hy => e hy

theorem subdivide (z : X.Ch (p+1)) (hz : X.d p z = 0) (P : X.simplex (p+1) → Prop)
    {δ : ℝ} (hδ : 0 < δ) (h : ∀ x ∈ z.support, ∀ v : V (p+1) → Point (p+1),
      (∀ i j, dist (v i).val (v j).val < δ) → P (f.read v x)) :
    ∃ w : X.Ch (p+2), ∀ x ∈ (z + X.d (p+1) w).support, P x := by
  have u : 0 < ((p+1:ℕ):ℝ) := by positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one (div_pos hδ u) (by norm_num : (1:ℝ)/2 < 1)
  refine ⟨f.track (p+1) k z,?_⟩
  have g := f.track_d z k
  rw [hz,map_zero,add_zero] at g
  rw [g,add_sub_cancel]
  exact f.divide_support z P k ((lt_div_iff₀' u).mp hk) h

end FiniteOrderTools.Strip.Affine
