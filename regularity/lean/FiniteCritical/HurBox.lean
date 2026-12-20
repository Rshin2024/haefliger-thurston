import FiniteCritical.HurBoxMap

/-!
Based maps from the simplex and cube. Both the map and a homotopy
relative to the cubical boundary descend through the stick-breaking
quotient. The target space needs no separation hypothesis.
-/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped unitInterval Topology

variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}
  {f g : C(S k,Y)}

def loop (hf : Based y f) : GenLoop (Fin k) Y y :=
  ⟨f.comp (box k),fun u hu => hf _ (box_rim u hu)⟩

lemma loop_apply (hf : Based y f) (u : B k) : loop hf u = f (box k u) := rfl

omit [TopologicalSpace Y] in
lemma box_factors {F : B k → Y} (h : ∀ u ∈ Cube.boundary (Fin k), F u = y) :
    Function.FactorsThrough F (box k) := by
  intro u v e
  by_cases a : Rim (box k u)
  · have b : Rim (box k v) := e ▸ a
    exact (h u ((box_rim_iff _).mp a)).trans (h v ((box_rim_iff _).mp b)).symm
  · exact congrArg F (box_unique e a)

lemma present (g : GenLoop (Fin k) Y y) : ∃ (f : C(S k,Y)) (hf : Based y f), loop hf = g := by
  let e := box_factors (k:=k) (F:=g.val) g.property
  let f := (box_quotient k).lift g.val e
  have a (u : B k) : f (box k u) = g u :=
    ContinuousMap.congr_fun ((box_quotient k).lift_comp g.val e) u
  refine ⟨f,?_,?_⟩
  · intro t ht
    obtain ⟨u,rfl⟩ := box_surjective k t
    exact (a u).trans (g.property u ((box_rim_iff _).mp ht))
  · exact GenLoop.ext _ _ a

def boxTime (k : ℕ) : C(I × B k, I × S k) := (ContinuousMap.id I).prodMap (box k)

lemma boxTime_quotient (k : ℕ) : Topology.IsQuotientMap (boxTime k) := by
  refine .of_surjective_continuous ?_ (boxTime k).continuous
  rintro ⟨s,t⟩
  obtain ⟨u,rfl⟩ := box_surjective k t
  exact ⟨(s,u),rfl⟩

theorem relate (hf : Based y f) (hg : Based y g)
    (h : GenLoop.Homotopic (loop hf) (loop hg)) :
    ∃ H : C(I × S k,Y), (∀ t, H (0,t) = f t) ∧ (∀ t, H (1,t) = g t) ∧
      ∀ r t, Rim t → H (r,t) = y := by
  obtain ⟨p⟩ := h
  let z : C(I × B k,Y) := p.toHomotopy.toContinuousMap
  have edge (r : I) (u : B k) (hu : u ∈ Cube.boundary (Fin k)) : z (r,u) = y :=
    (p.eq_fst r hu).trans ((loop hf).property u hu)
  have e : Function.FactorsThrough z (boxTime k) := by
    rintro ⟨r,u⟩ ⟨s,v⟩ eq
    have a : r = s := congrArg Prod.fst eq
    subst s
    exact box_factors (F:=fun x => z (r,x)) (edge r) (congrArg Prod.snd eq)
  let H := (boxTime_quotient k).lift z e
  have a (r : I) (u : B k) : H (r,box k u) = z (r,u) :=
    ContinuousMap.congr_fun ((boxTime_quotient k).lift_comp z e) (r,u)
  refine ⟨H,?_,?_,?_⟩
  · intro t
    obtain ⟨u,rfl⟩ := box_surjective k t
    exact (a 0 u).trans (p.apply_zero u)
  · intro t
    obtain ⟨u,rfl⟩ := box_surjective k t
    exact (a 1 u).trans (p.apply_one u)
  · intro r t ht
    obtain ⟨u,rfl⟩ := box_surjective k t
    exact (a r u).trans (edge r u ((box_rim_iff _).mp ht))

theorem erase (hf : Based y f)
    (h : GenLoop.Homotopic (loop hf) GenLoop.const) :
    ∃ H : C(I × S k,Y), (∀ t, H (0,t) = f t) ∧ (∀ t, H (1,t) = y) ∧
      ∀ r t, Rim t → H (r,t) = y := by
  let g : C(S k,Y) := ContinuousMap.const _ y
  have hg : Based y g := fun _ _ => rfl
  have he : loop hg = GenLoop.const := GenLoop.ext _ _ (fun _ => rfl)
  rw [← he] at h
  exact relate hf hg h

end FiniteOrderTools.Hur
