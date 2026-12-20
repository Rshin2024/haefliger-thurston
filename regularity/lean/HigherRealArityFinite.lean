import HigherRealArity

/-! Any individual algebraic chain uses only finitely many jet family
labels. A partial retraction through one fixed countable label set
therefore preserves the whole chain. -/

noncomputable section
namespace HaefligerThurston.Jets.Supports
open Module MvPolynomial WeightedCE WeightedCE.Grading Sharp

variable {A R J : Type} [CommRing A]

def Fixed (s : Finset J) (f : J → Option ℕ) (g : ℕ → Option J) : Prop :=
  ∀ j ∈ s, (f j).bind g = some j

lemma Fixed.smaller {s t : Finset J} {f : J → Option ℕ} {g : ℕ → Option J}
    (h : Fixed t f g) (hst : s ⊆ t) : Fixed s f g :=
  fun j hj => h j (hst hj)

lemma partial_retraction (s : Finset J) : ∃ f g, Fixed s f g := by
  classical
  let e := Fintype.equivFin (↥s)
  let f : J → Option ℕ := fun x => if h : x ∈ s then some (e ⟨x,h⟩).val else none
  let g : ℕ → Option J := fun i =>
    if h : i < Fintype.card (↥s) then some (e.symm ⟨i,h⟩).val else none
  refine ⟨f,g,fun j hj => ?_⟩
  simp only [f,dite_eq_left hj,Option.bind_some,g,dite_eq_left (e ⟨j,hj⟩).isLt]
  simp

lemma finite_poly (p : Poly R J A) :
    ∃ s, ∀ f g, Fixed s f g → subst R A g (subst R A f p) = p := by
  classical
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨∅,fun _ _ _ => by rw [subst_C,subst_C]⟩
  | add p q hp hq =>
    obtain ⟨s,hs⟩ := hp
    obtain ⟨t,ht⟩ := hq
    refine ⟨s∪t,fun f g h => ?_⟩
    rw [map_add,map_add,hs _ _ (h.smaller Finset.subset_union_left),
      ht _ _ (h.smaller Finset.subset_union_right)]
  | mul_X p x hp =>
    obtain ⟨s,hs⟩ := hp
    refine ⟨insert x.1 s,fun f g h => ?_⟩
    rw [map_mul,map_mul,hs _ _ (h.smaller (Finset.subset_insert _ _)),subst_X]
    have he := h x.1 (Finset.mem_insert_self ..)
    cases e : f x.1 with
    | none => simp [e] at he
    | some n =>
      have hn : g n = some x.1 := by simpa [e] using he
      simp [direction,e,subst_X,hn]

variable [Algebra ℚ A] [DecidableEq R] [Fintype R]
    (D : Supports R A) (s : ℝ)

lemma finite_field (x : D.field J s) :
    ∃ u, ∀ f g, Fixed u f g → D.fieldsAt g s (D.fieldsAt f s x) = x := by
  classical
  choose z hz using fun a : R => finite_poly (x.val a)
  refine ⟨Finset.univ.biUnion z,fun f g h => ?_⟩
  apply Subtype.ext
  funext a
  rw [fieldsAt_apply,fieldsAt_apply]
  exact hz a _ _ (h.smaller (fun j hj => Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hj⟩))

lemma finite_series (x : Laurent (D.region J s)) :
    ∃ u, ∀ f g, Fixed u f g → D.seriesAt g s (D.seriesAt f s x) = x := by
  classical
  induction x using Laurent.induction (D.region J s) with
  | zero => exact ⟨∅,fun _ _ _ => by simp⟩
  | one n v =>
    obtain ⟨u,hu⟩ := D.finite_field s v
    exact ⟨u,fun f g h => by rw [seriesAt_pure,seriesAt_pure,hu _ _ h]⟩
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨u∪v,fun f g h => ?_⟩
    rw [map_add,map_add,hu _ _ (h.smaller Finset.subset_union_left),
      hv _ _ (h.smaller Finset.subset_union_right)]

lemma finite_chain (x : E (Laurent (D.region J s))) :
    ∃ u, ∀ f g, Fixed u f g →
      (D.change g s).chain ((D.change f s).chain x) = x := by
  classical
  simp only [GradedMap.chain,AlgHom.toLinearMap_apply]
  induction x using CliffordAlgebra.left_induction with
  | algebraMap c => exact ⟨∅,fun _ _ _ => by simp only [AlgHom.commutes]⟩
  | add x y hx hy =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := hy
    refine ⟨u∪v,fun f g h => ?_⟩
    rw [map_add,map_add,hu _ _ (h.smaller Finset.subset_union_left),
      hv _ _ (h.smaller Finset.subset_union_right)]
  | ι_mul x a hx =>
    obtain ⟨u,hu⟩ := hx
    obtain ⟨v,hv⟩ := D.finite_series s a
    refine ⟨u∪v,fun f g h => ?_⟩
    rw [map_mul,map_mul,ExteriorAlgebra.map_apply_ι,ExteriorAlgebra.map_apply_ι,
      hu _ _ (h.smaller Finset.subset_union_left)]
    exact congrArg (fun y => ExteriorAlgebra.ι ℚ y * x) (hv _ _ (h.smaller Finset.subset_union_right))

theorem through_countable (x : E (Laurent (D.region J s))) :
    ∃ (f : J → Option ℕ) (g : ℕ → Option J),
      (D.change g s).chain ((D.change f s).chain x) = x := by
  obtain ⟨u,h⟩ := D.finite_chain s x
  obtain ⟨f,g,hfg⟩ := partial_retraction u
  exact ⟨f,g,h f g hfg⟩

end HaefligerThurston.Jets.Supports
