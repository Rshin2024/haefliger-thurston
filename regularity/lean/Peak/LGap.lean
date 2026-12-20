import Peak.LData

/-! # At most three excluded dyadic bands per pair -/
noncomputable section
namespace Peak.Layer
variable {n : ℕ} {d : Shape} {ι : Type}

def holes (n : ℕ) (x : ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun k => 1 < wh k.val * x ∧ wh k.val * x < 8

lemma holes_lt {x : ℝ} (hx : 0 ≤ x) {k l : Fin n}
    (hk : k ∈ holes n x) (hl : l ∈ holes n x) : l.val < k.val + 3 := by
  by_contra! e
  have h : 8 * wh k.val ≤ wh l.val := by
    unfold wh
    rw [mul_comm,show (8:ℝ) = 2 ^ (3:ℕ) by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) e
  have le := mul_le_mul_of_nonneg_right h hx
  rw [mul_assoc] at le
  exact (Finset.mem_filter.mp hl).2.2.not_ge
    ((show (8:ℝ) ≤ 8 * (wh k.val * x) from le_mul_of_one_le_right
      (by norm_num) (Finset.mem_filter.mp hk).2.1.le).trans le)

theorem holes_card (n : ℕ) {x : ℝ} (hx : 0 ≤ x) : (holes n x).card ≤ 3 := by
  let f : Fin n → Fin 3 := fun i => ⟨i.val % 3, Nat.mod_lt _ (by decide)⟩
  have inj : Set.InjOn f (holes n x) := by
    intro i hi j hj h
    have a := holes_lt hx hi hj
    have b := holes_lt hx hj hi
    have e : i.val % 3 = j.val % 3 := congrArg Fin.val h
    exact Fin.ext (by omega)
  simpa using Finset.card_le_card_of_injOn f (s:=holes n x) (t:=Finset.univ)
    (fun _ _ => Finset.mem_univ _) inj

def gapRate (n : ℕ) (f : ι → D d) (y : E d) (p : ι × ι) : ℝ :=
  wh n ^ 10 / ((n:ℝ)+1) * dist (f p.1 y) (f p.2 y)

def lost [Fintype ι] (n : ℕ) (f : ι → D d) (y : E d) : Finset (Fin n) :=
  Finset.univ.biUnion fun p => holes n (gapRate n f y p)

variable [Fintype ι]

theorem lost_card (n : ℕ) (f : ι → D d) (y : E d) :
    (lost n f y).card ≤ Fintype.card (ι × ι) * 3 := by
  unfold lost
  refine Finset.card_biUnion_le.trans ?_
  have h : ∀ p : ι × ι, 0 ≤ gapRate n f y p := by
    intro p
    unfold gapRate wh
    positivity
  exact (Finset.sum_le_sum (fun p _ => holes_card n (h p))).trans (by simp)

theorem outside {k : Fin n} {f : ι → D d} {y : E d} (hk : k ∉ lost n f y) (p : ι × ι) :
    input n k.val f y p ≤ 1 ∨ 8 ≤ input n k.val f y p := by
  have he : input n k.val f y p = min 8 (wh k.val * gapRate n f y p) := by
    unfold input band gapRate
    congr 1
    ring
  rw [he]
  by_cases h : wh k.val * gapRate n f y p ≤ 1
  · exact Or.inl ((min_le_right _ _).trans h)
  right
  apply le_min le_rfl
  by_contra! e
  exact hk (Finset.mem_biUnion.mpr ⟨p, Finset.mem_univ _,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,lt_of_not_ge h,e⟩⟩)

end Peak.Layer
