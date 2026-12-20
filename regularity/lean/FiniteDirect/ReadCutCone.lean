import FiniteDirect.Order
import FiniteDirect.ReadCutHomotopy

/-!
# Every family whose linear path has been replaced by a frame cone
can be realized by a finite framed germ cocycle up to homotopy.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open ReadCut

variable {n : ℕ} {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

lemma extract_from_frame (f : C(X,Framed n))
    (F : ∀ x, Frame (normalBundle n (f x).val.1))
    (hM : ∀ r, ContinuousOn (fun x => (F x).M r)
      {x | Live (bar (FiniteGerms.GL (Model n))) r (normalBundle n (f x).val.1)})
    (h : f.Homotopic ⟨fun x => (F x).point,
      Frame.continuous_point F f.continuous.subtype_val.fst hM⟩) :
    ∃ m, ∃ d : FramedCover n m X, f.Homotopic d.realize := by
  let A : Family n X := ⟨⟨fun x => (f x).val.1,f.continuous.subtype_val.fst⟩,F,hM⟩
  obtain ⟨m,d,g⟩ := A.finite
  exact ⟨m,d,h.trans g⟩

end FiniteOrderTools.FiniteGerms
