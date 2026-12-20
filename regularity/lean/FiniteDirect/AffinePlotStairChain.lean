import FiniteDirect.AffinePlotList

/-!
# The staircase and its homotopy on smooth plot chains

Pull back the original smooth plot over each ordered subtuple
of points. Affine naturality on raw tuples and the right-translation
identity for pullbacks give the chain and homotopy formulas.
-/

noncomputable section
namespace FiniteOrderTools.AffinePlot.Stairs
open Refinement.Tuples Finsupp

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {n m p : ℕ}

def differential (n : ℕ) : Chain E (n+1) →ₗ[ℤ] Chain E n :=
  linearCombination ℤ (fun σ => ∑ i : Fin (n+2), (-1:ℤ)^i.val • atom (σ.face i))

lemma differential_atom (σ : Plot E (n+1)) :
    differential n (atom σ) = ∑ i : Fin (n+2), (-1:ℤ)^i.val • atom (σ.face i) := by
  rw [differential,atom,linearCombination_single,one_smul]

def draw (σ : Plot E n) (p : ℕ) : Raw (Point n) →+ Chain E p :=
  render (fun v => atom (σ.pull v))

lemma draw_vector (σ : Plot E n) (v : Fin (p+1) → Point n) :
    draw σ p (word (List.ofFn v)) = atom (σ.pull v) :=
  render_vector (fun w => atom (σ.pull w)) v

lemma draw_standard (σ : Plot E n) : draw σ n (standard n) = atom σ := by
  rw [standard,draw_vector,Plot.pull_identity]

lemma draw_boundary (σ : Plot E n) (p : ℕ) (z : Raw (Point n)) :
    differential p (draw σ (p+1) z) = draw σ p (boundary _ z) := by
  apply render_boundary (fun v => atom (σ.pull v)) (fun v => atom (σ.pull v))
    (differential p).toAddMonoidHom _ z
  intro v
  simp only [LinearMap.toAddMonoidHom_coe,differential_atom,Plot.face_pull]

lemma draw_pull (σ : Plot E n) (v : Fin (m+1) → Point n) (p : ℕ) (z : Raw (Point m)) :
    draw σ p (reindex (bary v) z) = draw (σ.pull v) p z := by
  rw [draw,draw,render_map]
  simp only [Plot.pull_comp,Function.comp_def]

def split (n k : ℕ) : Chain E n →ₗ[ℤ] Chain E n :=
  linearCombination ℤ (fun σ => draw σ n (mesh n k (standard n)))

def traceMesh (n k : ℕ) : Chain E n →ₗ[ℤ] Chain E (n+1) :=
  linearCombination ℤ (fun σ => draw σ (n+1) (hom n k (n+1) (standard n)))

lemma split_atom (σ : Plot E n) (k : ℕ) :
    split n k (atom σ) = draw σ n (mesh n k (standard n)) := by
  rw [split,atom,linearCombination_single,one_smul]

lemma traceMesh_atom (σ : Plot E n) (k : ℕ) :
    traceMesh n k (atom σ) = draw σ (n+1) (hom n k (n+1) (standard n)) := by
  rw [traceMesh,atom,linearCombination_single,one_smul]

theorem split_boundary (v : Chain E (n+1)) (k : ℕ) :
    differential n (split (n+1) k v) = split n k (differential n v) := by
  apply on_support ((differential n).comp (split (n+1) k)) ((split n k).comp (differential n)) v
  intro σ _
  change differential n (split _ _ (atom σ)) = split _ _ (differential n (atom σ))
  rw [split_atom,draw_boundary,mesh_boundary,standard_boundary,differential_atom]
  simp only [map_sum,map_zsmul,← mesh_affine,draw_pull,Plot.face,split_atom]

lemma traceMesh_boundary_atom (σ : Plot E (n+1)) (k : ℕ) :
    differential (n+1) (traceMesh (n+1) k (atom σ)) + traceMesh n k (differential n (atom σ)) =
      split (n+1) k (atom σ) - atom σ := by
  have e := congrArg (draw σ (n+1)) (hom_boundary k (n+1) (standard_length (n+1)))
  rw [map_add,map_sub,draw_standard] at e
  rw [traceMesh_atom,draw_boundary,split_atom,← e,add_right_inj,differential_atom,standard_boundary]
  simp only [map_sum,map_zsmul,← hom_affine,draw_pull,Plot.face,traceMesh_atom]

theorem traceMesh_boundary (v : Chain E (n+1)) (k : ℕ) :
    differential (n+1) (traceMesh (n+1) k v) + traceMesh n k (differential n v) =
      split (n+1) k v - v := by
  have e := on_support ((differential (n+1)).comp (traceMesh (n+1) k) +
    (traceMesh n k).comp (differential n)) (split (n+1) k - LinearMap.id) v
  simp only [LinearMap.add_apply,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply] at e
  exact e (fun σ _ => traceMesh_boundary_atom σ k)

theorem split_cycle (v : Chain E (n+1)) (h : differential n v = 0) (k : ℕ) :
    differential n (split (n+1) k v) = 0 ∧
      differential (n+1) (traceMesh (n+1) k v) = split (n+1) k v - v := by
  have e := traceMesh_boundary v k
  rw [h,map_zero,add_zero] at e
  exact ⟨by rw [split_boundary,h,map_zero],e⟩

end FiniteOrderTools.AffinePlot.Stairs
