import Family.MUniversal
import Family.MCoherent

/-!
# Hurewicz surjectivity from additivity on based simplices

The label of each simplex is the homotopy class after straightening.
Every homotopy class occurs on the difference of a based simplex and
the constant simplex, whose faces agree separately.
-/
noncomputable section
namespace HTFamily.M
open FiniteOrderTools FiniteOrderTools.Hur
open CategoryTheory Simplicial
open scoped Topology

theorem hurewicz_of_factor {Y : Type} [TopologicalSpace Y] {m : ℕ} (y : Y)
    (low : ∀ i < m+2, Subsingleton (π_ i Y y))
    (factor : ∀ {A : Type} [AddCommGroup A] (w : C(S (m+2),Y) → A),
      (∀ g : C(S (m+3),Y), ∑ i : Fin (m+4), (-1:ℤ)^i.val • w (face i g) = 0) →
      ∃ L : Additive (π_ (m+2) Y y) →+ A, ∀ b : BasedSimplex (m+2) y,
        w b.val = L (M.classOf b) + w (still (m+2) y).val) :
    ∃ f : Additive (π_ (m+2) Y y) →+
      ↥((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) (m+2)),
      Function.Surjective f := by
  obtain ⟨a,d,hd,hr⟩ := coherent low
  let K := TopCat.toSSet.obj (TopCat.of Y)
  let read (j : ℕ) : K _⦋j⦌ ≃ C(S j,Y) := (TopCat.of Y).toSSetObjEquiv _
  let w : K _⦋m+2⦌ → Additive (π_ (m+2) Y y) := fun σ => label hd (read (m+2) σ)
  have h : Generates K w := by
    constructor
    · intro v
      obtain ⟨f,hf⟩ := classOf_onto y v
      let g := still (m+2) y
      refine ⟨(read (m+2)).symm f.val,(read (m+2)).symm g.val,?_,?_⟩
      · intro i
        apply (read (m+1)).injective
        apply ContinuousMap.ext
        intro t
        exact f.property (Hur.insert i t) ⟨i,insert_zero i t⟩
      · change label hd f.val - label hd g.val = v
        rw [label_based hd f,label_based hd g]
        exact (congrArg₂ (· - ·) hf classOf_still).trans (sub_zero _)
    · intro B _ u hu
      let v : C(S (m+2),Y) → B := fun f => u ((read (m+2)).symm f)
      have hv (g : C(S (m+3),Y)) :
          ∑ i : Fin (m+4), (-1:ℤ)^i.val • v (face i g) = 0 :=
        hu ((read (m+3)).symm g)
      obtain ⟨L,hL⟩ := factor v hv
      obtain ⟨t,ht⟩ := factor_label hd hr v hv L hL
      exact ⟨L,fun e => t (read (m+1) e),fun σ => ht (read (m+2) σ)⟩
  exact h.homology_surjection

end HTFamily.M
