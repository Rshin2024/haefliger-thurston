import FiniteDirect.Order
import FiniteDirect.AboveSing
import FiniteDirect.StripHomology

/-!
# Alternating sums on sphere faces as integral cycles
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Strip Hur SphereGlue Filter Finsupp
open scoped Topology unitInterval
variable {k : ℕ} {X : Obj} {Y : Type} [TopologicalSpace Y]

def sumFaces (X : Obj) (x : Fin (k+2) → X.simplex k) : X.Ch k :=
  ∑ i, (-1:ℤ)^i.val • X.gen (x i)

lemma cycle_faces (X : Obj) (x : Fin (k+3) → X.simplex (k+1))
    (h : ∀ (i : Fin (k+3)) (j : Fin (k+2)) (a : Fin (k+3)) (b : Fin (k+2)),
      i.succAbove ∘ j.succAbove = a.succAbove ∘ b.succAbove →
        X.face j (x i) = X.face b (x a)) :
    X.d k (sumFaces X x) = 0 := by
  classical
  let D : Obj := { simplex := fun s => V s → Fin (k+3)
                   pull := fun u f => f ∘ u
                   pull_id := fun _ => rfl
                   pull_comp := fun _ _ _ => rfl }
  let u (a : Fin (k+3) × Fin (k+2)) : V k → Fin (k+3) := a.1.succAbove ∘ a.2.succAbove
  let F (v : V k → Fin (k+3)) :=
    if e : ∃ a, u a = v then X.face e.choose.2 (x e.choose.1) else X.face 0 (x 0)
  let L : D.Ch k →ₗ[ℤ] X.Ch k := linearCombination ℤ (fun v => X.gen (F v))
  have eq (i : Fin (k+3)) (j : Fin (k+2)) :
      L (D.gen (D.face j (D.face i (id : V (k+2) → Fin (k+3))))) = X.gen (X.face j (x i)) := by
    have he : ∃ a, u a = u (i,j) := ⟨(i,j),rfl⟩
    change L (D.gen (u (i,j))) = _
    unfold L
    rw [Obj.gen,linearCombination_single,one_smul]
    unfold F
    rw [dite_eq_left he]
    exact congrArg X.gen (h _ _ i j he.choose_spec)
  have H := congrArg L (D.d_sq (D.gen (id : V (k+2) → Fin (k+3))))
  simp only [Obj.d_gen,map_sum,map_zsmul,eq,map_zero] at H
  simpa only [sumFaces,map_sum,map_zsmul,Obj.d_gen] using H

lemma facet_face (i : Fin (k+3)) (j : Fin (k+2)) (a : Fin (k+3)) (b : Fin (k+2))
    (e : i.succAbove ∘ j.succAbove = a.succAbove ∘ b.succAbove) :
    face j (facet i) = face b (facet a) := by
  apply ContinuousMap.ext
  intro t
  apply Subtype.ext
  exact (stdSimplex.map_comp_apply j.succAbove i.succAbove t).trans
    ((congrArg (fun v => stdSimplex.map v t) e).trans
      (stdSimplex.map_comp_apply b.succAbove a.succAbove t).symm)

lemma sphere_cycle (k : ℕ) :
    (sing (Edge (k+1))).d k (sumFaces _ (facet (k:=k+1))) = 0 :=
  cycle_faces _ _ facet_face

lemma map_sphere_cycle (f : C(Edge (k+1),Y)) :
    (sing Y).d k (sumFaces _ (fun i => f.comp (facet i))) = 0 :=
  cycle_faces _ _ fun i j a b e => congrArg (fun g => f.comp g) (facet_face i j a b e)

lemma invisible_of_pair (f : C(Edge k,Y))
    (h : ∀ {A : Type} [AddCommGroup A] (w : C(S k,Y) → A), Cocycle w →
      pair (sing Y) w (sumFaces _ (fun i => f.comp (facet i))) = 0) : Invisible f := by
  intro A _ w hw
  simpa only [sumFaces,map_sum,map_zsmul,pair_gen] using h w hw

lemma invisible_homotopic {f g : C(Edge (k+1),Y)} (h : f.Homotopic g)
    (hg : Invisible g) : Invisible f := by
  obtain ⟨H⟩ := h
  let u : C(Edge (k+1),C(I,Y)) := ContinuousMap.curry (H.toContinuousMap.comp
    ⟨Prod.swap,continuous_swap⟩)
  have e₀ (i : Fin (k+3)) : endpoint false (u.comp (facet i)) = f.comp (facet i) :=
    ContinuousMap.ext fun t => H.apply_zero (facet i t)
  have e₁ (i : Fin (k+3)) : endpoint true (u.comp (facet i)) = g.comp (facet i) :=
    ContinuousMap.ext fun t => H.apply_one (facet i t)
  intro A _ w hw
  have e := movie_pair hw (map_sphere_cycle u)
  simp only [sumFaces,map_sum,map_zsmul,movie_gen,e₀,e₁,pair_gen] at e
  exact e.symm.trans (hg w hw)

end FiniteOrderTools.FiniteGerms.Above
