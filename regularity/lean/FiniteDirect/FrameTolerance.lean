import FiniteDirect.Order
import FiniteDirect.FrameTest

/-! Choosing one amount of displacement before the fine partition. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front

variable {d : FramedCover n m X} {b : Buffer d} {x : X}

set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

omit [FiniteDirect.Regularity] in
private lemma uniform_radius [CompactSpace X] {P Q : Type}
    [NormedAddCommGroup P] [NormedAddCommGroup Q] {f : X → P} {g : X → Q}
    (hf : Continuous f) (hg : Continuous g) (G : Set (X × P × Q)) (ho : IsOpen G)
    (he : ∀ x, (x,f x,g x) ∈ G) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x p q, ‖p - f x‖ < δ → ‖q - g x‖ < δ → (x,p,q) ∈ G := by
  let W : X × P × Q → X × P × Q := fun z => (z.1,f z.1 + z.2.1,g z.1 + z.2.2)
  have hw : Continuous W := continuous_fst.prodMk
    (((hf.comp continuous_fst).add continuous_snd.fst).prodMk
      ((hg.comp continuous_fst).add continuous_snd.snd))
  have hk : (univ : Set X) ×ˢ ({0} : Set (P × Q)) ⊆ W ⁻¹' G := by
    rintro ⟨x,u⟩ ⟨_,hu⟩
    change u = 0 at hu
    subst u
    change (x,f x+0,g x+0) ∈ G
    rw [add_zero,add_zero]
    exact he x
  obtain ⟨U,V,_,hv,hU,hV,hsub⟩ := generalized_tube_lemma isCompact_univ
    isCompact_singleton (ho.preimage hw) hk
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (hv.mem_nhds (hV (mem_singleton 0)))
  refine ⟨δ,hδ,fun x p q hp hq => ?_⟩
  have hm : (p-f x,q-g x) ∈ Metric.ball (0 : P × Q) δ := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def]
    exact max_lt hp hq
  have hz := hsub (show (x,p-f x,q-g x) ∈ U ×ˢ V from ⟨hU (mem_univ x),hball hm⟩)
  change (x,f x+(p-f x),g x+(q-g x)) ∈ G at hz
  rwa [add_sub_cancel,add_sub_cancel] at hz

lemma Registry.radius [CompactSpace X] (D : Registry b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x (C : Param n m) (J : Inc n m),
      ‖C - central d x‖ < δ → ‖J - vert n m‖ < δ → Good D x C J := by
  let G : Set (X × Param n m × Inc n m) := {z | Good D z.1 z.2.1 z.2.2}
  have ho : IsOpen G := Good.open_good D
  have he : ∀ x : X, (x,central d x,vert n m) ∈ G := Good.center D
  exact uniform_radius (P:=Param n m) (Q:=Inc n m) (f:=central d) (g:=fun _ => vert n m)
    (central_cont d) continuous_const G ho he

namespace Buffer.Permitted

variable {C C' : Param n m}
lemma add (h : b.Permitted x C) (h' : b.Permitted x C') : b.Permitted x (C+C') := by
  intro i hi
  change C.1 i + C'.1 i = 0
  rw [h i hi,h' i hi,add_zero]

lemma sub (h : b.Permitted x C) (h' : b.Permitted x C') : b.Permitted x (C-C') := by
  intro i hi
  change C.1 i - C'.1 i = 0
  rw [h i hi,h' i hi,sub_zero]

lemma smul (h : b.Permitted x C) (t : ℝ) : b.Permitted x (t • C) := by
  intro i hi
  change t • C.1 i = 0
  rw [h i hi]
  exact smul_zero (A:=Op n) t

lemma right (b : Buffer d) (x : X) (v : Model n) :
    b.Permitted x (vert n m v) := fun _ _ => rfl

end Buffer.Permitted

end Front
end FiniteOrderTools.FiniteGerms
