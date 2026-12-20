import FiniteCritical.HurSphereGlobe
import FiniteCritical.HurSphereGlue

/-!
Parametrizing a glued boundary by a based simplex. With only the
zeroth face nonconstant this parametrization is homotopic, relative
to the full rim, to the given face. This works for every target space
and includes dimension zero.
-/

noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval

variable {k : ℕ}

variable {Y : Type} [TopologicalSpace Y] {y : Y}
    {f : Fin (k+2) → C(S k,Y)}

open Radial

namespace SphereGlue

def project (k : ℕ) : C(S k,Edge k) :=
  ⟨fun t => ⟨globe k t,globe_rim k t⟩,(globe k).continuous.subtype_mk _⟩

lemma other_coord (t : S k) {i : Fin (k+1)} (hi : t.val i = 0) :
    ∃ j, j ≠ i := by
  by_contra! e
  have hz (j : Fin (k+1)) : t.val j = 0 := (congrArg t.val (e j)).trans hi
  have h := t.property.2
  simp [hz] at h

end SphereGlue

def traceFaces (hf : ∀ i, Based y (f i)) : C(S k,Y) :=
  (SphereGlue.glue hf).comp (SphereGlue.project k)

lemma trace_eval (hf : ∀ i, Based y (f i)) (t : S k) (i : Fin (k+2)) (z : S k)
    (h : globe k t = insert i z) : traceFaces hf t = f i z := by
  have e : SphereGlue.project k t = SphereGlue.cover k (i,z) := Subtype.ext h
  exact (congrArg (SphereGlue.glue hf) e).trans (SphereGlue.eval hf i z)

lemma trace_based (hf : ∀ i, Based y (f i)) :
    Based y (traceFaces hf) := by
  intro t ht
  obtain ⟨i,hi⟩ := ht
  obtain ⟨j,hj⟩ := SphereGlue.other_coord t hi
  have e (m : Fin (k+1)) : (globe k t).val m.succ = 0 := by
    rw [globe_succ,gain_zero (show Rim t from ⟨i,hi⟩),zero_mul]
  obtain ⟨u,hu⟩ := insert_of_zero i.succ _ (e i)
  have h : Rim u := rim_other (i:=i.succ) (j:=j.succ) (by rw [hu,e])
    (fun a => hj (Fin.succ_injective _ a))
  exact (trace_eval hf t i.succ u hu.symm).trans (hf _ u h)

lemma trace_single_start (hf : ∀ i, Based y (f i)) {g : C(S k,Y)} (h₀ : f 0 = g)
    (hrest : ∀ i, i ≠ 0 → ∀ t, f i t = y) (t : S k) :
    traceFaces hf t = g (core k t) := by
  subst g
  by_cases h : gain t = 1
  · exact trace_eval hf t _ _ (globe_face_zero h)
  have u := core_rim h
  obtain ⟨i,e⟩ := u
  have z : (globe k t).val i.succ = 0 := by rw [globe_succ,e,mul_zero]
  obtain ⟨v,hv⟩ := insert_of_zero _ _ z
  exact (trace_eval hf t _ _ hv.symm).trans
    ((hrest _ (Fin.succ_ne_zero i) v).trans (hf 0 (core k t) ⟨i,e⟩).symm)

theorem trace_single (hf : ∀ i, Based y (f i)) {g : C(S k,Y)} (h₀ : f 0 = g)
    (hrest : ∀ i, i ≠ 0 → ∀ t, f i t = y) :
    ∃ H : C(I × S k,Y), (∀ t, H (0,t) = traceFaces hf t) ∧
      (∀ t, H (1,t) = g t) ∧ ∀ r t, Rim t → H (r,t) = y := by
  refine ⟨g.comp (push k), fun t => (trace_single_start hf h₀ hrest t).symm, ?_, ?_⟩
  · intro t
    exact congrArg g (push_one t)
  · intro r t ht
    have hg : Based y g := h₀ ▸ hf 0
    exact (congrArg g (push_rim r ht)).trans (hg t ht)

end FiniteOrderTools.Hur

