import Pair.GMerge
import FiniteDirect.GermFill
import FiniteDirect.HurConeChains

/-!
# Positive integral singular homology below the first nonzero degree

Coning every singular simplex to the chosen point gives compatible faces.
The cone identity then fills positive-degree cycles, including degree one.
-/
noncomputable section
namespace HTPair.G
open FiniteOrderTools Hur
open scoped Topology unitInterval

namespace SingularCone

variable {Y : Type} [TopologicalSpace Y] {y : Y} {k : ℕ}

private abbrev Operator (Y : Type) [TopologicalSpace Y] (k : ℕ) :=
  C(S k,Y) → C(S (k+1),Y)

private def Front (c : Operator Y k) : Prop := ∀ f, face 0 (c f) = f

private def Side (d : Operator Y (k+1)) (c : Operator Y k) : Prop :=
  ∀ i : Fin (k+2), ∀ f, face i.succ (d f) = c (face i f)

private def Agree (a : Fin (k+2) → C(S k,Y)) : Prop :=
  ∀ i j s t, insert i s = insert j t → a i s = a j t

private def Fit (c : Operator Y k) : Prop :=
  ∀ (f : C(S (k+1),Y)) (i j : Fin (k+2)) (s t : S (k+1)),
    insert i.succ s = insert j.succ t → c (face i f) s = c (face j f) t

private theorem fill_boundary (hk : 0 < k) (h₀ : Subsingleton (π_ 0 Y y))
    (hₖ : Subsingleton (π_ k Y y)) (a : Fin (k+2) → C(S k,Y)) (h : Agree a) :
    ∃ g : C(S (k+1),Y), ∀ i, face i g = a i := by
  have hj : Function.FactorsThrough (SphereGlue.pieces a) (SphereGlue.cover k) := by
    rintro ⟨i,s⟩ ⟨j,t⟩ he
    exact h i j s t (congrArg Subtype.val he)
  let q := SphereGlue.cover_quotient k
  let f := q.lift (SphereGlue.pieces a) hj
  obtain ⟨g,e⟩ := Extension.simplex_extension hk h₀ hₖ f
  refine ⟨g,fun i => ContinuousMap.ext fun z => ?_⟩
  exact (e (SphereGlue.cover k (i,z))).trans
    (ContinuousMap.congr_fun (q.lift_comp _ hj) (i,z))

private lemma overlap (i : Fin (k+2)) {s t : S (k+1)} (h : insert 0 s = insert i.succ t) :
    ∃ u : S k, s = insert i u ∧ t = insert 0 u := by
  have hs : s.val i = 0 := by
    rw [←insert_other 0 s i,h,Fin.zero_succAbove,insert_zero]
  obtain ⟨u,rfl⟩ := insert_of_zero i s hs
  refine ⟨u,rfl,insert_injective i.succ ?_⟩
  rw [←h]
  simpa only [Fin.zero_succAbove,Fin.predAbove_right_zero] using (insert_swap 0 i u).symm

private def sides (c : Operator Y k) (f : C(S (k+1),Y)) :
    Fin (k+3) → C(S (k+1),Y) := Fin.cases f (fun i => c (face i f))

private lemma front_side {c : Operator Y k} (hc : Front c)
    (f : C(S (k+1),Y)) (i : Fin (k+2)) (s t : S (k+1))
    (h : insert 0 s = insert i.succ t) : f s = c (face i f) t := by
  obtain ⟨u,rfl,rfl⟩ := overlap i h
  exact (ContinuousMap.congr_fun (hc (face i f)) u).symm

private lemma match_faces {c : Operator Y k} (hc : Front c) (e : Fit c)
    (f : C(S (k+1),Y)) : Agree (sides c f) := by
  intro i j s t h
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact congrArg f (insert_injective 0 h)
  · exact front_side hc f _ _ _ h
  · exact (front_side hc f _ _ _ h.symm).symm
  · exact e f _ _ _ _ h

private theorem next {c : Operator Y k} (h : Front c) (e : Fit c)
    (h₀ : Subsingleton (π_ 0 Y y)) (hₖ : Subsingleton (π_ (k+1) Y y)) :
    ∃ d : Operator Y (k+1), Front d ∧ Side d c := by
  choose d hd using fun f =>
    fill_boundary (Nat.zero_lt_succ k) h₀ hₖ (sides c f) (match_faces h e f)
  exact ⟨d,fun f => hd f 0,fun i f => hd f i.succ⟩

private lemma common (i : Fin (k+2)) (v : Fin (k+1)) {s t : S (k+1)}
    (h : insert i.succ s = insert (i.succAbove v).succ t) :
    ∃ u : S k, s = insert v.succ u ∧ t = insert (v.predAbove i).succ u := by
  have hv : s.val v.succ = 0 := by
    rw [←insert_other i.succ s v.succ,h,Fin.succ_succAbove_succ,insert_zero]
  obtain ⟨u,rfl⟩ := insert_of_zero _ _ hv
  refine ⟨u,rfl,insert_injective (i.succAbove v).succ ?_⟩
  rw [←h]
  simpa only [Fin.succ_succAbove_succ,Fin.succ_predAbove_succ] using
    (insert_swap i.succ v.succ u).symm

private lemma side_fit {c : Operator Y k} {d : Operator Y (k+1)} (h : Side d c) : Fit d := by
  intro f i j s t he
  by_cases hij : j = i
  · subst j
    rw [insert_injective _ he]
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hij
  obtain ⟨u,rfl,rfl⟩ := common i v he
  have hs : face v (face i f) = face (v.predAbove i) (face (i.succAbove v) f) :=
    ContinuousMap.ext fun z => congrArg f (insert_swap i v z).symm
  change face v.succ (d (face i f)) u =
    face (v.predAbove i).succ (d (face (i.succAbove v) f)) u
  rw [h,h,hs]

private lemma start (h₀ : Subsingleton (π_ 0 Y y)) :
    ∃ c : Operator Y 0, Front c ∧ Fit c := by
  let := Extension.path_of_zero h₀
  let z : S 0 := stdSimplex.vertex 0
  let p := fun f : C(S 0,Y) => PathConnectedSpace.somePath y (f z)
  let w := stdSimplexHomeomorphUnitInterval
  let c : Operator Y 0 := fun f =>
    ⟨fun t => p f (w t),(p f).continuous.comp w.continuous⟩
  have hz (t : S 0) : t = z := by
    let _ : Unique (Fin (0+1)) := ⟨⟨0⟩,by intro j; apply Fin.ext; change j.val = 0; omega⟩
    exact Subsingleton.elim _ _
  have v₀ (t : S 0) : insert 0 t = stdSimplex.vertex 1 := by
    rw [hz t]
    exact stdSimplex.map_vertex _ _
  have v₁ (i : Fin 1) (t : S 0) : insert i.succ t = stdSimplex.vertex 0 := by
    rw [hz t]
    exact (stdSimplex.map_vertex i.succ.succAbove (0 : Fin 1)).trans (by simp)
  refine ⟨c,?_,?_⟩
  · intro f
    apply ContinuousMap.ext
    intro t
    change p f (w (insert 0 t)) = f t
    rw [v₀,hz t]
    exact (p f).target
  intro f i j s t he
  by_cases hij : j = i
  · subst j
    rw [insert_injective _ he]
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hij
  obtain ⟨u,rfl,rfl⟩ := common i v he
  rw [v₁,v₁]
  exact (p _).source.trans (p _).source.symm

private lemma operators (h : ∀ i ≤ k, Subsingleton (π_ i Y y)) :
    ∃ c : Operator Y k, Front c ∧ Fit c := by
  induction k with
  | zero => exact start (h 0 (le_refl _))
  | succ k ih =>
    obtain ⟨c,hc,e⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨d,hf,hs⟩ := next hc e (h 0 (by omega)) (h (k+1) (le_refl _))
    exact ⟨d,hf,side_fit hs⟩

open CategoryTheory Limits

private theorem vanishing (hk : 0 < k) (h : ∀ i ≤ k, Subsingleton (π_ i Y y)) :
    IsZero ((TopCat.toSSet.obj (TopCat.of Y)).homology (ModuleCat.of ℤ ℤ) k) := by
  obtain _|k := k
  · exact False.elim (Nat.lt_irrefl _ hk)
  obtain ⟨c,hc,e⟩ := operators (k:=k) (y:=y) (fun i hi => h i (by omega))
  obtain ⟨d,hf,hs⟩ := next hc e (h 0 (by omega)) (h (k+1) (le_refl _))
  exact cone_vanish d c hf hs

end SingularCone

theorem homology_below_of (h : Obstruction) (n r : ℕ) (hr : 2 ≤ r) (hn : 1 ≤ n)
    (i : ℕ) (hi : 0 < i) (hl : i < firstDegree n r) :
    CategoryTheory.Limits.IsZero
      ((TopCat.toSSet.obj (TopCat.of (Fiber n r))).homology (ModuleCat.of ℤ ℤ) i) := by
  let x : Fiber n r := @PlainFiniteHaefliger.basepoint ⟨r-1⟩ n
  exact SingularCone.vanishing (y := x) hi fun j hj =>
    ((combined h n r hr hn).first x).1 j (hj.trans_lt hl)

end HTPair.G
