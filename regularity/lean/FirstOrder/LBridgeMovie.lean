import FirstOrder.LBridgeCore
import FiniteDirect.StripPrism

/-!
# Transporting the signed prism to reduced integral homology

The arbitrary time change need only respect the face equations of the
movie. The endpoint operators on the ambient assembly group are identified
on generators, with time true minus time false as the orientation.
-/

noncomputable section
namespace HTFirst.Local

open FiniteOrderTools FiniteOrderTools.Placement.Linear

variable {n p : ℕ} {I : Type}

theorem movie_homol (H : Strip.Movie (obj n I) (obj n I))
    (hH : ∀ {k} (u : Arr n I k), H.ok u)
    (M N : (X n I).A →+ (X n I).A)
    (hM : ∀ {k} (u : Arr n I k), M (Model.gen (M:=X n I) u) =
      Model.gen (M:=X n I) (H.endpoint true u))
    (hN : ∀ {k} (u : Arr n I k), N (Model.gen (M:=X n I) u) =
      Model.gen (M:=X n I) (H.endpoint false u))
    (z : (X n I).complex.cycles p) :
    M z.val - N z.val ∈ (X n I).complex.bounds p :=
  degreewise_homol (P:=H.send true) (Q:=H.send false)
    (fun u => ⟨_,H.send_gen true u,hM u⟩)
    (fun u => ⟨_,H.send_gen false u,hN u⟩)
    (fun v hv => H.cycle v (fun x _ => hH x) hv) z

/-- The frequent special case of a strip map compared with the identity. -/
theorem strip_identity (F : Strip.Map (obj n I) (obj n I))
    (fill : ∀ {k} (v : (obj n I).Ch (k+1)), (obj n I).d k v = 0 →
      ∃ w : (obj n I).Ch (k+2), (obj n I).d (k+1) w = F.push (k+1) v - v)
    (z : (X n I).complex.cycles p) :
    (toModel F).linear z.val - z.val ∈ (X n I).complex.bounds p :=
  degreewise_homol (P:=F.push) (Q:=fun _ => LinearMap.id)
    (M:=(toModel F).linear) (N:=AddMonoidHom.id _)
    (fun u => ⟨_,F.push_gen u,Model.Map.linear_gen (toModel F) u⟩)
    (fun u => ⟨u,rfl,rfl⟩) fill z

end HTFirst.Local
