import Ortho.TransportPrism
import FiniteDirect.GermPathLift
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.Algebra.Group.Equiv.TypeTags

/-!
# Postcomposition by a map homotopic to the identity

The induced map is between groups based at x and its image. The
homotopy itself need not fix x. Its trace at x gives the moving rim.
-/

noncomputable section
namespace RegularityProfile.Ortho
open FiniteOrderTools FiniteOrderTools.Hur
open scoped Topology unitInterval

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ} {x : X}

namespace Transport

def post (f : C(X,Y)) (p : GenLoop (Fin k) X x) : GenLoop (Fin k) Y (f x) :=
  ⟨f.comp p.val, fun u hu => congrArg f (p.property u hu)⟩

lemma post_apply (f : C(X,Y)) (p : GenLoop (Fin k) X x) (u : B k) :
    post f p u = f (p u) := rfl

theorem post_rel (f : C(X,Y)) {p q : GenLoop (Fin k) X x}
    (h : GenLoop.Homotopic p q) : GenLoop.Homotopic (post f p) (post f q) :=
  ContinuousMap.HomotopicRel.comp_continuousMap h f

theorem post_transAt (f : C(X,Y)) (i : Fin k) (p q : GenLoop (Fin k) X x) :
    post f (GenLoop.transAt i p q) = GenLoop.transAt i (post f p) (post f q) := by
  apply GenLoop.ext
  intro t
  simp only [post_apply, GenLoop.transAt, GenLoop.coe_copy]
  split <;> rfl

private lemma loop_rel {p q : C(S k,X)} (hp : Based x p) (hq : Based x q) :
    GenLoop.Homotopic (loop hp) (loop hq) ↔ p.HomotopicRel q {t | Rim t} := by
  rw [Sticks.homotopic_iff]
  constructor
  · rintro ⟨H,h₀,h₁,hb⟩
    exact ⟨⟨⟨H,h₀,h₁⟩,fun s t ht => (hb s t ht).trans (hp t ht).symm⟩⟩
  rintro ⟨H⟩
  exact ⟨H.toHomotopy.toContinuousMap,H.apply_zero,H.apply_one,fun s t ht =>
    (H.eq_fst s ht).trans (hp t ht)⟩

private lemma based_post (f : C(X,Y)) {p : C(S k,X)} (hp : Based x p) :
    Based (f x) (f.comp p) := fun t ht => congrArg f (hp t ht)

private lemma move_all {a b : X} {f : C(S k,X)} (hf : Based a f) (p : Path a b) :
    ∃ G : C(I × S k,X), (∀ t, G (0,t) = f t) ∧ ∀ r t, Rim t → G (r,t) = p r := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst k
    exact ⟨f.comp ContinuousMap.snd, fun _ => rfl, fun _ t ht => (rim_empty t ht).elim⟩
  exact Extension.move h hf p

/-- A homotopy to the identity reflects based homotopy of loops.
The endpoints of the given homotopy may have different base values. -/
theorem post_reflects {h : C(X,X)} (H : h.Homotopy (ContinuousMap.id X))
    {p q : GenLoop (Fin k) X x}
    (he : GenLoop.Homotopic (post h p) (post h q)) : GenLoop.Homotopic p q := by
  obtain ⟨f,hf,rfl⟩ := present p
  obtain ⟨g,hg,rfl⟩ := present q
  have hfg := (loop_rel (based_post h hf) (based_post h hg)).mp he
  apply (loop_rel hf hg).mpr
  refine moving_end (H.compContinuousMap f) (H.compContinuousMap g) hfg ?_
  intro s t ht
  change H (s,f t) = H (s,g t)
  rw [hf t ht, hg t ht]

/-- Every class at h x is represented by the image of a class at x. -/
theorem post_onto {h : C(X,X)} (H : h.Homotopy (ContinuousMap.id X))
    (p : GenLoop (Fin k) X (h x)) :
    ∃ q : GenLoop (Fin k) X x, GenLoop.Homotopic (post h q) p := by
  obtain ⟨f,hf,rfl⟩ := present p
  obtain ⟨G,h₀,hb⟩ := move_all hf (H.evalAt x)
  let g : C(S k,X) := ⟨fun t => G (1,t), G.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have hg : Based x g := fun t ht => (hb 1 t ht).trans (H.apply_one x)
  let K : f.Homotopy g := ⟨G,h₀,fun _ => rfl⟩
  refine ⟨loop hg, (loop_rel (based_post h hg) hf).mpr ?_⟩
  refine common_start (H.symm.compContinuousMap g) K.symm ?_
  intro s t ht
  change H (unitInterval.symm s,g t) = G (unitInterval.symm s,t)
  rw [hg t ht]
  exact (hb _ _ ht).symm

end Transport

end RegularityProfile.Ortho

