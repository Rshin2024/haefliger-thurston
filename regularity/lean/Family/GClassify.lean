import FiniteDirect.RecoveryExtractNull
import FiniteDirect.AboveValue

/-!
# Assigning based classes to free sphere maps

We choose a path for the value at the collapsed rim separately for each
map. Equality of the resulting based classes suffices for free homotopy.
-/
noncomputable section
namespace HTFamily.G
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms
open scoped Topology unitInterval

variable {k : ℕ} {Y : Type} [TopologicalSpace Y]

private lemma descend_rim (hk : 0 < k) (H : C(I × S k, Y))
    (he : ∀ r t u, Rim t → Rim u → H (r,t) = H (r,u)) :
    ∃ G : C(I × Edge k, Y), ∀ r t, G (r,SphereGlue.project k t) = H (r,t) := by
  have hq : Topology.IsQuotientMap (Extension.over (SphereGlue.project k)) :=
    project_time_quotient hk
  have e : Function.FactorsThrough H (Extension.over (SphereGlue.project k)) := by
    rintro ⟨r,t⟩ ⟨s,u⟩ h
    change (r,SphereGlue.project k t) = (s,SphereGlue.project k u) at h
    obtain ⟨rfl,hp⟩ := Prod.mk.inj h
    rcases project_fibers hp with rfl | ⟨ht,hu⟩
    · rfl
    exact he r t u ht hu
  exact ⟨hq.lift H e, fun r t => ContinuousMap.congr_fun (hq.lift_comp H e) (r,t)⟩

private lemma based_representative (hk : 0 < k) (y : Y)
    (h₀ : Subsingleton (π_ 0 Y y)) (f : C(Edge k, Y)) :
    ∃ g : C(Edge k, Y), f.Homotopic g ∧ Based y (g.comp (SphereGlue.project k)) := by
  let := Extension.path_of_zero h₀
  obtain ⟨u,hu⟩ := SphereGlue.rim_point hk
  have hb : Based (f (SphereGlue.project k u)) (f.comp (SphereGlue.project k)) :=
    fun t ht => congrArg f ((project_fibers_iff t u).mpr (.inr ⟨ht,hu⟩))
  let p := PathConnectedSpace.somePath (f (SphereGlue.project k u)) y
  obtain ⟨H,hf,hr⟩ := Extension.move hk hb p
  obtain ⟨G,hG⟩ := descend_rim hk H (fun r t v ht hv => (hr r t ht).trans (hr r v hv).symm)
  let g : C(Edge k, Y) := ⟨fun z => G (1,z), by fun_prop⟩
  refine ⟨g, ⟨⟨G, ?_, fun _ => rfl⟩⟩, ?_⟩
  · intro z
    obtain ⟨t,rfl⟩ := project_surjective hk z
    exact (hG 0 t).trans (hf t)
  · intro t ht
    exact (hG 1 t).trans ((hr 1 t ht).trans p.target)

theorem classify_maps [FiniteDirect.Regularity] {n k : ℕ} (hk : 0 < k)
    (y : Framed n) (h₀ : Subsingleton (π_ 0 (Framed n) y)) :
    ∃ φ : C(Hur.SphereGlue.Edge k, Framed n) → (π_ k (Framed n) y),
      ∀ f g, φ f = φ g → f.Homotopic g := by
  choose F hF using based_representative hk y h₀
  let a (f : C(Edge k, Framed n)) : Above.Mark k y :=
    ⟨(F f).comp (SphereGlue.project k), (hF f).2⟩
  refine ⟨fun f => (Above.cls (a f)).toMul, ?_⟩
  intro f g h
  have he : Above.cls (a f) = Above.cls (a g) := congrArg Additive.ofMul h
  obtain ⟨H,hf,hg,hr⟩ := Above.cls_eq.mp he
  obtain ⟨G,hG⟩ := descend_rim hk H (fun r t u ht hu => (hr r t ht).trans (hr r u hu).symm)
  have e : (F f).Homotopic (F g) := by
    refine ⟨⟨G, ?_, ?_⟩⟩
    · intro z
      obtain ⟨t,rfl⟩ := project_surjective hk z
      exact (hG 0 t).trans (hf t)
    · intro z
      obtain ⟨t,rfl⟩ := project_surjective hk z
      exact (hG 1 t).trans (hg t)
  exact (hF f).1.trans (e.trans (hF g).1.symm)

end HTFamily.G
