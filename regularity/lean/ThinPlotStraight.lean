import ThinPlotNormalize

/-!
# Straightening homotopy on tails of simultaneous smooth plots

Face identities are equalities of whole plots after one common finite
discard. The resulting germ identity therefore produces a literal
filling on the complement of a finite set of slots.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open AffinePlot Refinement Finsupp Filter
open AffinePlot.Stairs (slab slab_boundary)

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {a : Weight I} {n m : ℕ}

def bandRaw (σ : Simplex a D P n) (m : ℕ) : Tuples.Raw (Mark n) →+ Chains a D P m :=
  Stairs.render (fun v => generator (σ.sweep v))

lemma bandRaw_bound (σ : Simplex a D P n) (m : ℕ) (z : Tuples.Raw (Mark n)) :
    remainder m (boundary m (bandRaw σ (m+1) z)) =
      remainder m (bandRaw σ m (Tuples.boundary _ z)) := by
  let F := fun v : Fin (m+2) → Mark n => generator (σ.sweep v)
  let G := fun v : Fin (m+1) → Mark n => generator (σ.sweep v)
  let B := (remainder m).comp (boundary (a:=a) (D:=D) (P:=P) m).toAddMonoidHom
  have e : ∀ v, B (F v) = ∑ i : Fin (m+2), (-1:ℤ)^i.val •
      remainder m (G (fun j => v (i.succAbove j))) := by
    intro v
    change remainder m (boundary _ (generator (σ.sweep v))) = _
    rw [boundary_generator,map_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_zsmul]
    apply congrArg ((-1:ℤ)^i.val • ·)
    apply remainder_generator
    filter_upwards [σ.thin] with j hj
    exact Prism.sweep_face hj v i
  have h := Stairs.render_boundary F (fun v => remainder m (G v)) B e z
  rw [render_target G (remainder m)] at h
  exact h

lemma bandRaw_side (σ : Simplex a D P (n+1)) (i : Fin (n+2)) (m : ℕ)
    (z : Tuples.Raw (Mark n)) :
    remainder m (bandRaw σ m (Tuples.reindex (Prism.liftFace i) z)) =
      remainder m (bandRaw (σ.face i) m z) := by
  rw [bandRaw,bandRaw,Stairs.render_map,← render_target,← render_target]
  apply congrArg (fun f => Stairs.render f z)
  funext v
  apply remainder_generator
  filter_upwards [σ.thin] with j hj
  exact (Prism.sweep_side hj i v).symm

lemma bandRaw_low (σ : Simplex a D P n) :
    remainder n (bandRaw σ n (Tuples.word (List.ofFn low))) = remainder n (generator σ) := by
  rw [bandRaw,Stairs.render_vector]
  apply remainder_generator
  filter_upwards [σ.thin] with j hj
  exact Prism.sweep_low hj

def straighten (n : ℕ) : Chains a D P n →ₗ[ℤ] Chains a D P n :=
  linearCombination ℤ (fun σ => generator (σ.sweep high))

def prism (n : ℕ) : Chains a D P n →ₗ[ℤ] Chains a D P (n+1) :=
  linearCombination ℤ (fun σ => bandRaw σ (n+1) (slab n))

lemma straighten_gen (σ : Simplex a D P n) :
    straighten n (generator σ) = generator (σ.sweep high) := by
  rw [straighten,generator,linearCombination_single,one_smul]

lemma prism_gen (σ : Simplex a D P n) :
    prism n (generator σ) = bandRaw σ (n+1) (slab n) := by
  rw [prism,generator,linearCombination_single,one_smul]

lemma bandRaw_high (σ : Simplex a D P n) :
    bandRaw σ n (Tuples.word (List.ofFn high)) = straighten n (generator σ) := by
  rw [bandRaw,Stairs.render_vector,straighten_gen]

lemma prism_formula (σ : Simplex a D P (n+1)) :
    remainder (n+1) (boundary (n+1) (prism (n+1) (generator σ)) + prism n (boundary n (generator σ))) =
      remainder (n+1) (straighten (n+1) (generator σ) - generator σ) := by
  have e := congrArg (fun z => remainder _ (bandRaw σ (n+1) z)) (slab_boundary n)
  simp only [map_add,map_sub,map_sum,map_zsmul,bandRaw_side,bandRaw_low,bandRaw_high] at e
  rw [map_add,map_sub,prism_gen,bandRaw_bound,boundary_generator]
  simp only [map_sum,map_zsmul,prism_gen]
  exact e

theorem prism_boundary (v : Chains a D P (n+1)) :
    remainder (n+1) (boundary (n+1) (prism (n+1) v) + prism n (boundary n v)) =
      remainder (n+1) (straighten (n+1) v - v) := by
  let f := (boundary (a:=a) (D:=D) (P:=P) (n+1)).comp (prism (n+1)) + (prism n).comp (boundary n)
  let g := straighten (a:=a) (D:=D) (P:=P) (n+1) - LinearMap.id
  change remainder _ (f v) = remainder _ (g v)
  have he : v = ∑ σ ∈ v.support, v σ • generator σ := by
    simp only [generator,smul_single,smul_eq_mul,mul_one]
    exact v.sum_single.symm
  rw [he,map_sum,map_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [map_zsmul,map_zsmul,map_zsmul,map_zsmul]
  exact congrArg (v σ • ·) (prism_formula σ)

end HaefligerThurston.ThinArray
