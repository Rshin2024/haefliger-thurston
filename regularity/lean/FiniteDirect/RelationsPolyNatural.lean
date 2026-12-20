import FiniteDirect.RelationsPolynomial

/-!
# Polynomial marks restrict exactly to each ordered face

The injections indexing a surviving monomial factor uniquely through
the face. A vertex outside the face forces the full product to vanish,
also for tests with one extra barycentric factor.
-/

noncomputable section
namespace FiniteDirect.Recovery.Relations.Poly

open FiniteOrderTools Hur FiniteGerms FiniteTransport
open scoped Topology ContDiff

variable {A Y : Type} [TopologicalSpace Y] {p q j k : ℕ}

private theorem coord_image (v : Inc p j) (x : Δ p) (i : Fin (p+1)) :
    (stdSimplex.map v x).val (v i) = x.val i := by
  change FunOnFinite.linearMap ℝ ℝ (⇑v) x.val (v i) = _
  rw [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
  simp [v.injective.eq_iff]

private theorem coord_missing (v : Inc p j) (x : Δ p) (i : Fin (j+1))
    (h : i ∉ Set.range v) : (stdSimplex.map v x).val i = 0 := by
  have hne (a : Fin (p+1)) : v a ≠ i := fun he => h ⟨a,he⟩
  change FunOnFinite.linearMap ℝ ℝ (⇑v) x.val i = _
  rw [FunOnFinite.linearMap_apply_apply,Finset.sum_filter]
  simp [hne]

private theorem post_injective (v : Inc p j) :
    Function.Injective (fun u : Inc k p => u.trans v) := by
  intro u w e
  apply DFunLike.ext
  intro i
  exact v.injective (congrArg (fun z : Inc k j => z i) e)

private theorem post_exists (v : Inc p j) (w : Inc k j)
    (h : ∀ i, w i ∈ Set.range v) :
    w ∈ Set.range (fun u : Inc k p => u.trans v) := by
  choose a ha using h
  have hm : StrictMono a := by
    intro i l hil
    rw [← v.lt_iff_lt,ha,ha]
    exact w.strictMono hil
  refine ⟨OrderEmbedding.ofStrictMono a hm,?_⟩
  exact DFunLike.ext _ _ ha

theorem monomial_vanish (v : Inc p j) (w : Inc k j)
    (hw : w ∉ Set.range (fun u : Inc k p => u.trans v))
    (a : Option (Fin (k+1))) (x : Δ p) :
    monomial w a (stdSimplex.map v x).val = 0 := by
  have h : ¬∀ i, w i ∈ Set.range v := fun e => hw (post_exists v w e)
  obtain ⟨i,hi⟩ := not_forall.mp h
  unfold monomial
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (coord_missing v x (w i) hi),zero_mul]

theorem monomial_map (v : Inc p j) (u : Inc k p) (a : Option (Fin (k+1))) (x : Δ p) :
    monomial (u.trans v) a (stdSimplex.map v x).val = monomial u a x.val := by
  have he (i : Fin (k+1)) : (stdSimplex.map v x).val (u.trans v i) = x.val (u i) :=
    coord_image v x (u i)
  simp only [monomial,he]

theorem restrict_trans (f : C(Δ j,Y)) (v : Inc p j) (u : Inc k p) :
    restrict (restrict f v) u = restrict f (u.trans v) := by
  apply ContinuousMap.ext
  intro x
  exact congrArg f (stdSimplex.map_comp_apply u v x)

theorem eval_map (f : C(Δ j,Y)) (v : Inc p j) (x : Δ p)
    (d : C(Δ k,Y)) (a : Option (Fin (k+1))) :
    eval f (stdSimplex.map v x).val d a = eval (restrict f v) x.val d a := by
  unfold eval
  symm
  apply Fintype.sum_of_injective (fun u : Inc k p => u.trans v) (post_injective v)
  · intro w hw
    simp only [monomial_vanish v w hw a x,ite_self]
  · intro u
    rw [restrict_trans,monomial_map]

theorem marks_map (g : A → C(Δ q,Y)) (f : C(Δ j,Y)) (v : Inc p j) (x : Δ p) :
    marks g f (stdSimplex.map v x).val = marks g (restrict f v) x.val := by
  funext t
  exact eval_map f v x _ _

end FiniteDirect.Recovery.Relations.Poly
