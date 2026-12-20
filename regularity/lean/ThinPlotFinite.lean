import ThinPlotChains

/-!
# Finite exceptional slots in degree one

Embed a filling of an ordinary edge in one slot. The binary prism
formula then eliminates any finite exceptional set. In particular the
class of an edge depends only on its germ as an entire family of plots.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter AffinePlot Finsupp

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I} {n : ℕ}

def insertAt (a : Weight I) (i : I) (n : ℕ) : Chain (D × P) n →ₗ[ℤ] Chains a D P n :=
  linearCombination ℤ (fun σ => generator (Simplex.single a i σ))

lemma insert_atom (a : Weight I) (i : I) (σ : Plot (D × P) n) :
    insertAt a i n (atom σ) = generator (Simplex.single a i σ) := by
  rw [insertAt,atom,linearCombination_single,one_smul]

lemma mask_empty (σ : Simplex a D P n) : Simplex.mask ∅ σ = Simplex.base :=
  Simplex.ext (fun _ => Simplex.mask_out (by simp) σ)

lemma mask_all (σ : Simplex a D P n) : Simplex.mask Set.univ σ = σ :=
  Simplex.ext (fun _ => Simplex.mask_mem (Set.mem_univ _) σ)

lemma mask_one (i : I) (σ : Simplex a D P n) :
    Simplex.mask {i} σ = Simplex.single a i (σ.val i) := by
  apply Simplex.ext
  intro j
  by_cases h : j = i
  · subst j
    rw [Simplex.mask_mem (Set.mem_singleton i),Simplex.single_eq]
  · rw [Simplex.mask_out (S:={i}) h,Simplex.single_ne a h]

lemma mask_remove (S : Set I) {i : I} (hi : i ∉ S) (σ : Simplex a D P n) :
    Simplex.mask ({i} : Set I)ᶜ (Simplex.mask (Insert.insert i S) σ) =
      Simplex.mask S σ := by
  apply Simplex.ext
  intro j
  by_cases h : j = i
  · subst j
    rw [Simplex.mask_out (show i ∉ ({i} : Set I)ᶜ by simp),Simplex.mask_out hi]
  · rw [Simplex.mask_mem (show j ∈ ({i} : Set I)ᶜ from h)]
    by_cases hj : j ∈ S
    · rw [Simplex.mask_mem (Set.mem_insert_of_mem i hj),Simplex.mask_mem hj]
    · rw [Simplex.mask_out (show j ∉ Insert.insert i S by simp [h,hj]),Simplex.mask_out hj]

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma insert_boundary [ProperSpace D] [ProperSpace P] (a : Weight I) (i : I)
    (v : Chain (D × P) 2) : boundary 1 (insertAt a i 2 v) = insertAt a i 1 (d₂ v) := by
  apply on_support ((boundary 1).comp (insertAt a i 2)) ((insertAt a i 1).comp d₂) v
  intro σ _
  change boundary 1 (insertAt a i 2 (atom σ)) = insertAt a i 1 (d₂ (atom σ))
  rw [insert_atom,boundary_two,d₂_atom,map_add,map_sub,insert_atom,insert_atom,insert_atom]
  simp only [Simplex.face,Simplex.single_pull,Plot.face]

lemma one_slot (a : Weight I) (i : I) (σ : Plot (D × P) 1) :
    edgeClass (Simplex.single a i σ) = 0 := by
  obtain ⟨w,hw⟩ := AffinePlot.degree_one (atom σ)
  apply (Submodule.Quotient.mk_eq_zero _).mpr
  exact ⟨insertAt a i 2 w,by rw [insert_boundary,hw,insert_atom]⟩

lemma mask_finite (σ : Simplex a D P 1) {S : Set I} (h : S.Finite) :
    edgeClass (Simplex.mask S σ) = 0 := by
  classical
  induction S, h using Set.Finite.induction_on with
  | empty =>
    have e := edge_split ∅ σ
    rw [Set.compl_empty,mask_all] at e
    exact add_right_cancel (e.symm.trans (zero_add _).symm)
  | @insert i S hi _ ih =>
    rw [edge_split {i},mask_remove S hi,mask_one,one_slot,ih,add_zero]

lemma edge_congr {σ τ : Simplex a D P 1} (h : σ.val =ᶠ[cofinite] τ.val) :
    edgeClass σ = edgeClass τ := by
  let S := {i | σ.val i = τ.val i}
  have hs : Sᶜ.Finite := eventually_cofinite.mp h
  have e : Simplex.mask S σ = Simplex.mask S τ := by
    apply Simplex.ext
    intro i
    by_cases hi : i ∈ S
    · rw [Simplex.mask_mem hi,Simplex.mask_mem hi]
      exact hi
    · rw [Simplex.mask_out hi,Simplex.mask_out hi]
  rw [edge_split S σ,edge_split S τ,mask_finite σ hs,mask_finite τ hs,e]

end HaefligerThurston.ThinArray
