import ThinPlotHomology
import AffinePlotTuples
import TailHomology

/-!
# Simultaneous masks and evaluation on discrete tail vertices

Discarding a finite set of slots does not affect evaluation in the
tail group. Equalities obtained after one common discard are equalities
of simultaneous chains, before taking the projection to the slots.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot Finsupp

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I} {n : ℕ}

def chop (s : Finset I) (n : ℕ) : Chains a D P n →ₗ[ℤ] Chains a D P n :=
  linearCombination ℤ (fun σ => generator (Simplex.mask (s : Set I)ᶜ σ))

lemma chop_generator (s : Finset I) (σ : Simplex a D P n) :
    chop s n (generator σ) = generator (Simplex.mask (s : Set I)ᶜ σ) := by
  rw [chop,generator,linearCombination_single,one_smul]

lemma chop_equal {σ τ : Simplex a D P n} (h : σ.val =ᶠ[cofinite] τ.val) :
    ∀ᶠ s : Finset I in atTop, chop s n (generator σ) = chop s n (generator τ) := by
  classical
  have he := eventually_cofinite.mp h
  filter_upwards [eventually_ge_atTop he.toFinset] with s hs
  rw [chop_generator,chop_generator]
  apply congrArg generator
  apply Simplex.ext
  intro i
  by_cases hi : i ∈ s
  · have hn : i ∉ (s : Set I)ᶜ := fun h => h hi
    rw [Simplex.mask_out hn,Simplex.mask_out hn]
  · have hn : i ∈ (s : Set I)ᶜ := hi
    rw [Simplex.mask_mem hn,Simplex.mask_mem hn]
    exact Classical.byContradiction fun e => hi (hs (he.mem_toFinset.mpr e))

variable [ProperSpace D] [ProperSpace P]

lemma chop_boundary (s : Finset I) (v : Chains a D P (n+1)) :
    boundary n (chop s (n+1) v) = chop s n (boundary n v) := by
  apply on_support ((boundary n).comp (chop s (n+1))) ((chop s n).comp (boundary n)) v
  intro σ _
  change boundary n (chop s _ (generator σ)) = chop s n (boundary n (generator σ))
  rw [chop_generator,boundary_generator,boundary_generator]
  simp only [map_sum,map_zsmul,chop_generator,Simplex.face,Simplex.mask_pull]

def vertices (σ : Simplex a D P n) (j : Fin (n+1)) :=
  ThinArray.project a (σ.sample (corner j))

def read (n : ℕ) : Chains a D P n →ₗ[ℤ] Tail.Bar (tails a D P) :=
  linearCombination ℤ (fun σ => Stairs.bar (vertices σ))

lemma read_generator (σ : Simplex a D P n) :
    read n (generator σ) = Stairs.bar (vertices σ) := by
  rw [read,generator,linearCombination_single,one_smul]

lemma vertices_face (σ : Simplex a D P (n+1)) (j : Fin (n+2)) :
    Stairs.bar (vertices (σ.face j)) =
      Stairs.bar (fun k => vertices σ (j.succAbove k)) := by
  unfold vertices
  simp only [Simplex.sample_face,map_mul,map_inv,Stairs.bar_translate]

theorem read_boundary (v : Chains a D P (n+1)) :
    Tail.Bar.diff _ (read (n+1) v) = read n (boundary n v) := by
  apply on_support ((Tail.Bar.diff _).toIntLinearMap.comp (read (n+1)))
    ((read n).comp (boundary n)) v
  intro σ _
  change Stairs.barBoundary (read (n+1) (generator σ)) = read n (boundary n (generator σ))
  rw [read_generator,Stairs.bar_boundary,boundary_generator]
  simp only [map_sum,map_zsmul,read_generator,vertices_face]

lemma read_grade (v : Chains a D P n) : read n v ∈ Tail.Bar.grade _ n := by
  have he : v = ∑ σ ∈ v.support, v σ • generator σ := by
    simp only [generator,smul_single,smul_eq_mul,mul_one]
    exact v.sum_single.symm
  rw [he,map_sum]
  apply AddSubgroup.sum_mem
  intro σ _
  rw [map_zsmul,read_generator]
  exact AddSubgroup.zsmul_mem _ (Tail.Bar.gen_grade List.length_ofFn) _

lemma vertices_chop (s : Finset I) (σ : Simplex a D P n) :
    vertices (Simplex.mask (s : Set I)ᶜ σ) = vertices σ := by
  funext j
  apply project_eq.mpr
  filter_upwards [s.finite_toSet.compl_mem_cofinite] with i hi
  change ((Simplex.mask _ σ).val i).val _ = (σ.val i).val _
  rw [Simplex.mask_mem hi]

theorem read_chop (s : Finset I) (v : Chains a D P n) : read n (chop s n v) = read n v := by
  apply on_support ((read n).comp (chop s n)) (read n) v
  intro σ _
  change read n (chop s n (generator σ)) = read n (generator σ)
  rw [chop_generator,read_generator,read_generator,vertices_chop]

end HaefligerThurston.ThinArray
