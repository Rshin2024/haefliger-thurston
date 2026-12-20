import FiniteDirect.RelationsPrepare
import FiniteDirect.RelationsTransfer
import FiniteDirect.RelationsAssign
import FiniteDirect.RelationsExtract
import FiniteDirect.RelationsSheet
import FiniteDirect.RelationsTrace
import FiniteDirect.RelationsPrism
import FiniteDirect.RelationsFinite

/-!
# Recovering an integral relation on finitely many spherical cycles

The carrier includes the support of the one given bounding chain and
one extra simplex above each marked facet. The extra simplices supply
the domain for the attached collars. They carry no chain coefficients.
-/
noncomputable section
namespace FiniteDirect.Recovery.Relations

open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteGerms.Front
open FiniteTransport FiniteTransport.Box

variable [FiniteDirect.Regularity] {J ι : Type} [Fintype J] [Fintype ι]
    {n k : ℕ} {u : Family ι n k} {m : ι → ℕ}
    (d : ∀ c, FramedCover n (m c) (Edge k))
    (t : ∀ c, Trace (u c) (d c) (d c).U)

include t in
theorem marked_assignment (B : Board J ι k) (hB : Extends B)
    (F : C(X B,Framed n)) (hF : ∀ c x, F (inc B c x) = (d c).realize x) :
    Nonempty (Assign B u) := by
  obtain ⟨l,p,hp⟩ := match_ends B hB d F hF
  obtain ⟨b⟩ := Buffer.exists_buffer p
  obtain ⟨D⟩ := Registry.exists_registry b
  obtain ⟨L⟩ := lift_ends t (fun c => Classical.choice (hp c)) b
  obtain ⟨S⟩ := relative_sheet L D
  exact assignment S

open Poly

include t in
omit [Fintype J] in
theorem relation (a : ι → ℤ) (w : (Above.sing (Framed n)).Ch (k+1))
    (hw : (Above.sing (Framed n)).d k w = ∑ c, a c • fundamental (d c).realize) :
    ∃ z : (obj (center n)).Ch (k+1),
      (obj (center n)).d k z = ∑ c, a c • shell (u c) := by
  classical
  let f := fun c => (d c).realize
  obtain ⟨s,hws,hfs⟩ := finite_carrier f w
  let g : ↥s → C(Δ (k+1),Framed n) := Subtype.val
  have hf (c i) : ∃ b, (Above.sing (Framed n)).face 0 (g b) = facet (f c) i := by
    obtain ⟨b,hb,e⟩ := hfs c i
    exact ⟨⟨b,hb⟩,e⟩
  obtain ⟨B,hB,hb,hc,F,hF⟩ := prepare g f hf
  obtain ⟨P⟩ := marked_assignment d t B hB F hF
  have hi : ∀ σ ∈ w.support, Inside g B σ :=
    fun σ hσ x => hb _ (body_mem g ⟨σ,hws σ hσ⟩ x)
  have moves (c : ι) : ∃ z : (obj (center n)).Ch (k+1),
      (obj (center n)).d k z = shell (u c) - push g P k (fundamental (f c)) := by
    obtain ⟨S⟩ := hc c
    rw [push_fundamental]
    exact prism P S _ (fun i => site_eq g P (facet (f c) i))
  choose z hz using moves
  refine ⟨push g P (k+1) w + ∑ c, a c • z c,?_⟩
  rw [map_add,push_d g P w hi,hw,map_sum,map_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  rw [map_zsmul,map_zsmul,hz,← smul_add]
  exact congrArg (fun v => a c • v) (add_sub_cancel _ _)

end FiniteDirect.Recovery.Relations
