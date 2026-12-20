import Orbit.FData

noncomputable section
namespace HTOrbit.F
open Metric Filter
open scoped Topology

variable {d : Shape} {n : ℕ}

/-- Choose a local cell once, before choosing the supported fields or their codomain. -/
theorem sum_local {ι : Type*} [Fintype ι] (center : ι → E d) (b : ℝ)
    (hd : Pairwise (fun i j => Disjoint (closedBall (center i) b) (closedBall (center j) b)))
    (x : E d) :
    (∃ j, x ∈ closedBall (center j) b ∧
      ∀ {V : Type} [AddCommMonoid V] (h : ι → E d → V),
        (∀ i y, y ∉ closedBall (center i) b → h i y = 0) →
        (fun y => ∑ i, h i y) =ᶠ[𝓝 x] h j) ∨
    ((∀ i, x ∉ closedBall (center i) b) ∧
      ∀ {V : Type} [AddCommMonoid V] (h : ι → E d → V),
        (∀ i y, y ∉ closedBall (center i) b → h i y = 0) →
        (fun y => ∑ i, h i y) =ᶠ[𝓝 x] (fun _ => (0 : V))) := by
  classical
  have hnear : ∀ᶠ y in 𝓝 x, ∀ i,
      x ∉ closedBall (center i) b → y ∉ closedBall (center i) b := by
    refine eventually_all.mpr fun i => ?_
    by_cases hx : x ∈ closedBall (center i) b
    · exact Eventually.of_forall fun _ hi => (hi hx).elim
    · have he : ∀ᶠ y in 𝓝 x, y ∉ closedBall (center i) b :=
        isClosed_closedBall.compl_mem_nhds hx
      exact he.mono fun _ hy _ => hy
  by_cases hx : ∃ j, x ∈ closedBall (center j) b
  · obtain ⟨j, hj⟩ := hx
    refine Or.inl ⟨j, hj, ?_⟩
    intro V _ h hh
    filter_upwards [hnear] with y hy
    exact Finset.sum_eq_single_of_mem j (Finset.mem_univ j) fun i _ hij =>
      hh i y (hy i fun hi => Set.disjoint_left.mp (hd hij) hi hj)
  · have hnone : ∀ i, x ∉ closedBall (center i) b := not_exists.mp hx
    refine Or.inr ⟨hnone, ?_⟩
    intro V _ h hh
    filter_upwards [hnear] with y hy
    exact Finset.sum_eq_zero fun i _ => hh i y (hy i (hnone i))

variable {G : Grid d n} {x : E d} {r β B : ℝ}

private def vectorTerm (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p)
    (j : Cell d n) (y : E d) : E d :=
  if i = (z j).color then
    atom G.amp (G.bump j) (z j).θ (z j).ρ (z j).phase y • (z j).θ else 0

private theorem vectorTerm_out (h : Cells G x r β B) (z : Cell d n → Tone d)
    (i : Fin d.p) (j : Cell d n) (y : E d)
    (hy : y ∉ closedBall (G.center j) (2 * β / wh n ^ 8)) :
    vectorTerm G z i j y = 0 := by
  simp only [vectorTerm, atom, h.out j y hy, zero_mul, mul_zero, zero_smul, ite_self]

theorem Cells.vector_out (h : Cells G x r β B) (z : Cell d n → Tone d)
    (i : Fin d.p) (y : E d) (hy : y ∉ closedBall x r) : vector G z i y = 0 := by
  exact Finset.sum_eq_zero fun j _ =>
    vectorTerm_out h z i j y fun hj => hy (h.subset j hj)

/-- At a fixed spatial point at most one color has nonzero displacement. -/
theorem Cells.vector_pair (h : Cells G x r β B) (z : Cell d n → Tone d) (y : E d)
    {i j : Fin d.p} (hij : i ≠ j) :
    vector G z i y = 0 ∨ vector G z j y = 0 := by
  rcases sum_local G.center _ h.sep y with ⟨k, _, he⟩ | ⟨_, he⟩
  · have hv (l : Fin d.p) : vector G z l y = vectorTerm G z l k y :=
      (he (vectorTerm G z l) (vectorTerm_out h z l)).eq_of_nhds
    by_cases hc : i = (z k).color
    · right
      rw [hv, vectorTerm, ← hc, ite_eq_right hij.symm]
    · left
      rw [hv, vectorTerm, ite_eq_right hc]
  · exact Or.inl (he (vectorTerm G z i) (vectorTerm_out h z i)).eq_of_nhds

private def tensorTerm (G : Grid d n) (z : Cell d n → Tone d) (i : Fin d.p)
    (l : Ind d) (j : Cell d n) (y : E d) : ℝ :=
  if i = (z j).color then target G z j y l else 0

private theorem tensorTerm_out (h : Cells G x r β B) (z : Cell d n → Tone d)
    (i : Fin d.p) (l : Ind d) (j : Cell d n) (y : E d)
    (hy : y ∉ closedBall (G.center j) (2 * β / wh n ^ 8)) :
    tensorTerm G z i l j y = 0 := by
  simp only [tensorTerm, target, h.out j y hy, mul_zero, zero_mul, ite_self]

private theorem tensor_one (z : Cell d n → Tone d) (hz : ∀ j, Valid n (z j))
    (i : Fin d.p) (y : E d) (l : Ind d) :
    G.tensor z i 1 y l = ∑ j, tensorTerm G z i l j y := by
  have hd : fderiv ℝ ((1 : D d) : E d → E d) y = ContinuousLinearMap.id ℝ (E d) := by
    change fderiv ℝ (id : E d → E d) y = _
    rw [fderiv_id]
  have hj : jac (1 : D d) y = 1 := by
    rw [jac, hd]
    exact LinearMap.det_id
  rw [Grid.tensor, hj, one_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have ht : trans (ContinuousLinearMap.id ℝ (E d)) (z j).θ = (z j).θ := by
    ext k
    change inner ℝ (z j).θ (basis k) = (z j).θ k
    simp [basis, EuclideanSpace.inner_single_right]
  rw [hd, ht, dual, (hz j).unit, one_pow, inv_one, one_smul]
  by_cases hc : i = (z j).color <;> simp [Tone.eval, tensorTerm, target, oscill, hc]

/-- At a point the vector field and every tensor coordinate use a single common cell. -/
theorem Cells.local_expr (h : Cells G x r β B) (z : Cell d n → Tone d)
    (hz : ∀ j, Valid n (z j)) (i : Fin d.p) (y : E d) :
    (∃ j, (z j).color = i ∧
      vector G z i =ᶠ[𝓝 y]
        (fun t => atom G.amp (G.bump j) (z j).θ (z j).ρ (z j).phase t • (z j).θ) ∧
      ∀ l, G.tensor z i 1 y l = target G z j y l) ∨
    (vector G z i =ᶠ[𝓝 y] (fun _ => 0) ∧ ∀ l, G.tensor z i 1 y l = 0) := by
  rcases sum_local G.center _ h.sep y with ⟨j, _, he⟩ | ⟨_, he⟩
  · have hs : vector G z i =ᶠ[𝓝 y] vectorTerm G z i j :=
      he (vectorTerm G z i) (vectorTerm_out h z i)
    have hp (l : Ind d) : G.tensor z i 1 y l = tensorTerm G z i l j y := by
      rw [tensor_one z hz]
      exact (he (tensorTerm G z i l) (tensorTerm_out h z i l)).eq_of_nhds
    by_cases hc : i = (z j).color
    · refine Or.inl ⟨j, hc.symm, hs.trans (Eventually.of_forall fun _ => ite_eq_left hc), ?_⟩
      intro l
      rw [hp, tensorTerm, ite_eq_left hc]
    · refine Or.inr ⟨hs.trans (Eventually.of_forall fun _ => ite_eq_right hc), ?_⟩
      intro l
      rw [hp, tensorTerm, ite_eq_right hc]
  · refine Or.inr ⟨he (vectorTerm G z i) (vectorTerm_out h z i), ?_⟩
    intro l
    rw [tensor_one z hz]
    exact (he (tensorTerm G z i l) (tensorTerm_out h z i l)).eq_of_nhds

end HTOrbit.F
