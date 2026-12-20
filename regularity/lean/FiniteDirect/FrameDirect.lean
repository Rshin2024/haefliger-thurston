import FiniteDirect.Order
import FiniteDirect.FrameOscillation
import FiniteDirect.ReadCut
import FiniteDirect.FastInitial

/-!
# Direct connectivity of the framed germ space below the codimension

This argument uses finite charts with a common parameter on a sphere,
a mean coordinate in the space of local Cʳ diffeomorphisms, and a Cʳ
map of small amplitude with large derivative on a proper linear plane.
No classification or homology comparison is assumed in this result.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front
set_option synthInstance.maxHeartbeats 85000
set_option maxHeartbeats 800000
set_option maxRecDepth 3000

open Hur.SphereGlue

variable {i : ℕ} {d : FramedCover n m (Edge i)} {b : Buffer d} {δ : ℝ}
    (S : SmoothLift b δ) (Φ : Model n → Model n)
    (M : C(Edge i,FiniteGerms.GL (Model n)))

namespace SmoothLift

lemma endpoint {ε : ℝ} (hi : i < n) (hε : 0 < ε) (S : SmoothLift b (ε/2)) :
    ∃ (A : Aim b ε) (M : C(Edge i,FiniteGerms.GL (Model n))),
      Nonempty (EndData A S.r M) ∧
      ∃ w, (S.r.prodMk M).Homotopic (ContinuousMap.const _ w) := by
  obtain ⟨f,B,hf,hs,hinv,herr,p,hp⟩ := S.adjust hi (half_pos hε)
  let A : Aim b ε :=
    { Q := fun x => S.curve f x (S.r x)
      T := fun x => vert n m + S.correction B x
      cQ := S.curve_cont f hf
      cT := S.tangent_cont B
      perm := fun x => (S.curve_permission f x).self_of_nhds
      directions := S.tangent_support B
      small := by
        intro x
        unfold curve
        rw [add_sub_right_comm]
        have hl : ‖vert n m (f (S.r x))‖ = ‖f (S.r x)‖ := by
          change ‖((0 : Coef n m),f (S.r x))‖ = _
          rw [Prod.norm_def,norm_zero,max_eq_right (norm_nonneg _)]
        exact (norm_add_le _ _).trans_lt ((add_lt_add (S.close x)
          (hl.trans_lt (hs x))).trans_eq (add_halves ε))
      errors := by
        intro x
        rw [add_sub_cancel_left (vert n m) (S.correction B x)]
        exact (herr x).trans (half_lt_self hε) }
  exact ⟨A,B,⟨S.curve f,S.curve_smooth f hf,S.curve_fixed f,fun _ => rfl,
    S.tangent_calc f B hf hinv,S.curve_permission f⟩,p,hp⟩
end SmoothLift

lemma cover_contract (hi : i < n) (d : FramedCover n m (Edge i)) :
    ∃ y, d.realize.Homotopic (ContinuousMap.const _ y) := by
  let _ : CompactSpace (Edge i) := (sphereHomeo i).symm.compactSpace
  obtain ⟨b⟩ := Buffer.exists_buffer d
  obtain ⟨D⟩ := Registry.exists_registry b
  obtain ⟨ε,hε,h⟩ := D.radius
  obtain ⟨S⟩ := SmoothLift.exists_lift hi b (half_pos hε)
  obtain ⟨A,B,⟨e⟩,w,hw⟩ := S.endpoint hi hε
  exact e.contract (D:=D) h hw

theorem contract (hi : i < n) (f : C(Edge i,Framed n)) :
    ∃ y, f.Homotopic (ContinuousMap.const _ y) := by
  let _ : CompactSpace (Edge i) := (sphereHomeo i).symm.compactSpace
  obtain ⟨m,d,h⟩ := extract f
  obtain ⟨y,hy⟩ := cover_contract hi d
  exact ⟨y,h.trans hy⟩

theorem initial : InitialConnectivity := Fast.initial (fun _ _ h => contract h)

theorem through_lower (i n : ℕ) (hi : i < n) :
    Subsingleton (HomotopyGroup.Pi i (Framed n) (basepoint n)) :=
  initial n (Nat.zero_le i |>.trans_lt hi) i hi

#print axioms contract
#print axioms initial
#print axioms through_lower

end Front
end FiniteOrderTools.FiniteGerms
