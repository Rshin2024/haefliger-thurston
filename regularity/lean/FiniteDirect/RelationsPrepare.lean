import FiniteDirect.RelationsPolyBody
import FiniteDirect.RelationsPolySphere
import FiniteDirect.RelationsSweep
import FiniteDirect.RelationsCollar

/-!
# A common parameter space for a bounding chain and its marked spheres

All maps to the topological target are obtained by quotient descent.
The affine prism plots on the collars are smooth even though the
sphere parameterization by face marks is only piecewise polynomial.
-/

noncomputable section
namespace FiniteDirect.Recovery.Relations.Poly
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteTransport
open scoped Topology ContDiff

variable {A ι Y : Type} [Fintype A] [Fintype ι] [TopologicalSpace Y]
    {k : ℕ} (g : A → C(Δ (k+1),Y))

omit [Fintype ι] in
theorem mark_sphere (F : C(↥(body g),Y))
    (hF : ∀ a (x : Δ (k+1)), F ⟨marks g (g a) x.val,body_mem g a x⟩ = g a x)
    (f : C(Edge k,Y)) (hf : ∀ i, ∃ a, (Above.sing Y).face 0 (g a) = facet f i) :
    ∃ a : C(Edge k,↥(body g)),
      (∀ x, F (a x) = f x) ∧
      ∀ i x, (a (facePoint i x)).val = marks g (facet f i) x.val := by
  obtain ⟨v,hv⟩ := sphere_marks g f
  have live (x : Edge k) : ∃ h, F ⟨v x,h⟩ = f x := by
    obtain ⟨⟨i,t⟩,rfl⟩ := (cover_quotient k).surjective x
    obtain ⟨a,ha⟩ := hf i
    obtain ⟨h,e⟩ := paste_face g F hF a 0 t
    have ev : v (cover k (i,t)) = marks g ((Above.sing Y).face 0 (g a)) t.val := by
      rw [ha]
      exact hv i t
    refine ⟨ev.symm ▸ h, (congrArg F (Subtype.ext ev)).trans (e.trans ?_)⟩
    exact ContinuousMap.congr_fun ha t
  choose h e using live
  exact ⟨⟨fun x => ⟨v x,h x⟩, v.continuous.subtype_mk _⟩,e,hv⟩

theorem prepare [FiniteDirect.Regularity] (f : ι → C(Edge k,Y))
    (hf : ∀ c i, ∃ a, (Above.sing Y).face 0 (g a) = facet (f c) i) :
    ∃ B : Board (Tests A (k+1)) ι k, Extends B ∧
      (∀ x ∈ body g, start k x ∈ B.carrier) ∧
      (∀ c, Nonempty (Sweep B c (fun i => marks g (facet (f c) i)))) ∧
      ∃ F : C(X B,Y), ∀ c x, F (inc B c x) = f c x := by
  obtain ⟨hK,U,hU⟩ := paste g
  choose a ha he using fun c => mark_sphere g U hU (f c) (hf c)
  obtain ⟨B,hB,hb,hc,F,hF⟩ := attach (body g) hK U a
  refine ⟨B,hB,hb,?_,F,fun c x => (hF c x).trans (ha c x)⟩
  intro c
  exact sweep B c ⟨_,(a c).continuous.subtype_val⟩ _
    (fun i => (marks_smooth g (facet (f c) i)).of_le (by simp)) (he c) (hc c)

end FiniteDirect.Recovery.Relations.Poly
