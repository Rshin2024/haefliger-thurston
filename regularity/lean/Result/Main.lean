import Result.Obstruction

/-! # Haefliger–Thurston connectivity for each codimension and order

For an extended natural order at least one and a positive codimension,
the bound holds exactly when the order is one, the order is smooth,
or the codimension is one. The sphere statement uses actual extensions
with unchanged boundary values. -/

noncomputable section
namespace RegularityProfile
open scoped Topology

theorem pointwise (n : ℕ) (hn : 0 < n) (r : ℕ∞) (hr : 1 ≤ r)
    (x : Fiber r hr n) :
    (∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x)) ↔
      n = 1 ∨ r = 1 ∨ r = ⊤ := by
  constructor
  · intro h
    by_cases he : n = 1
    · exact Or.inl he
    cases r using ENat.recTopCoe with
    | top => exact Or.inr (Or.inr rfl)
    | coe k =>
      cases k with
      | zero => norm_num at hr
      | succ d =>
        by_cases hd : d = 0
        · subst d
          exact Or.inr (Or.inl (by simp))
        obtain ⟨i,_,hi,_,bad,_⟩ := first_obstruction d n (by omega) (by omega)
        exact False.elim ((not_subsingleton_iff_nontrivial.mpr (bad x)) (h i hi))
  · rintro (rfl|rfl|rfl) i hi
    · exact through_succ r hr 1 hn x i hi
    · exact at_one n hn x i
    · exact smooth_through n x i hi

theorem every_pair (n : ℕ) (hn : 0 < n) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ x : Fiber r hr n, ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x)) ↔
      n = 1 ∨ r = 1 ∨ r = ⊤ := by
  constructor
  · intro h
    let x := @basepoint ⟨r,hr⟩ n
    exact (pointwise n hn r hr x).mp (h x)
  · exact fun h x => (pointwise n hn r hr x).mpr h

theorem sphere_pair (n : ℕ) (hn : 0 < n) (r : ℕ∞) (hr : 1 ≤ r) :
    (∀ i : ℕ, i ≤ 2*n →
      ∀ f : C(↥(Metric.sphere (0 : E (i+1)) 1),Fiber r hr n),
        ∃ g : C(↥(Metric.closedBall (0 : E (i+1)) 1),Fiber r hr n),
          ∀ z : ↥(Metric.sphere (0 : E (i+1)) 1),
            g ⟨z.val,Metric.sphere_subset_closedBall z.property⟩ = f z) ↔
    n = 1 ∨ r = 1 ∨ r = ⊤ := by
  constructor
  · intro h
    by_cases he : n = 1
    · exact Or.inl he
    cases r using ENat.recTopCoe with
    | top => exact Or.inr (Or.inr rfl)
    | coe k =>
      cases k with
      | zero => norm_num at hr
      | succ d =>
        by_cases hd : d = 0
        · subst d
          exact Or.inr (Or.inl (by simp))
        obtain ⟨i,_,hi,f,bad,_⟩ := obstruction_map d n (by omega) (by omega)
        exact False.elim (bad (h i hi f))
  · rintro (rfl|rfl|rfl) i hi
    · exact through_succ_fill r hr 1 hn i hi
    · exact one_fill n hn i i le_rfl
    · exact smooth_fill n hn i hi

theorem refutation :
    ¬ ∀ n : ℕ, 0 < n → ∀ r : ℕ∞, ∀ hr : 1 ≤ r, ∀ x : Fiber r hr n,
      ∀ i : ℕ, i ≤ 2*n → Subsingleton (π_ i (Fiber r hr n) x) := by
  intro h
  have h₂ := (by_dimension 2 (by decide)).mp (h 2 (by decide))
  exact (by decide : (2:ℕ) ≠ 1) h₂

#print axioms pointwise
#print axioms every_pair
#print axioms sphere_pair
#print axioms refutation
#print axioms classification
#print axioms sharp_rank
#print axioms through_succ
#print axioms by_dimension
#print axioms first_obstruction
#print axioms plane
#print axioms change_regularities
#print axioms FinitePerfect.factor_line
#print axioms FinitePerfect.critical

end RegularityProfile
