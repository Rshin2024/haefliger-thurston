import FiniteDirect.RelationsReadLocal

/-!
# One motion along the spatial origin of a relation board

Glue the local germ formulas on the image of x ↦ (x,x,0). The ambient
representative can take arbitrary values elsewhere. The local formulas agree as
germs in two independent parameters, including along every marked sphere.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box Filter Set
open scoped Topology ContDiff

variable {ι J : Type} [Fintype ι] [Fintype J] {n m k : ℕ} {B : Board J ι k}
    {u : Relations.Family ι n k}
    {d : FramedCover n m (X B)} {b : Buffer d} {D : Registry b}

namespace Sheet
variable (S : Relations.Sheet B u D)

theorem glue :
    ∃ T : Motion n B, ∀ x : X B, S.LocalMotion x T := by
  let diag : X B → Inputs n B := fun x => (x,x,0)
  let K := Set.range diag
  have hc : IsCompact K := isCompact_range (show Continuous diag from
    continuous_id.prodMk (continuous_id.prodMk continuous_const))
  let q : ↥K → X B := fun p => p.val.1
  have hq : Continuous q := continuous_subtype_val.fst
  have hd (p : ↥K) : diag (q p) = p.val := by
    obtain ⟨y,hy⟩ := p.property
    change diag p.val.1 = p.val
    rw [←hy]
  choose maps hm using fun p : ↥K => S.local_formula (q p)
  have hu (p : ↥K) : S.LocalMotion (q p) (maps p) := (hm p).self_of_nhds
  have he (p : ↥K) : ∀ᶠ a in 𝓝 p, maps p =ᶠ[𝓝 a.val] maps a := by
    filter_upwards [(hq.tendsto p).eventually (hm p)] with a ha
    rw [← hd a]
    exact S.unique ha (hu a)
  obtain ⟨T,hT⟩ := Plaque.glue_on hc maps he
  refine ⟨T,fun x => ?_⟩
  let p : ↥K := ⟨diag x,x,rfl⟩
  exact (hu p).congr (hT p).symm

end Sheet
end FiniteDirect.Recovery.Relations
