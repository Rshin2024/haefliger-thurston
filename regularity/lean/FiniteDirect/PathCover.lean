import FiniteDirect.PathCocycle

/-! Continuous contractions on supporting subgroups and a scale on the
ambient discrete group suffice. No topology on the central extension. -/
noncomputable section
open Topology Filter
namespace FiniteOrderTools.Local.Scale
open FiniteOrderTools.Summation FiniteOrderTools.Paths
variable {G A : Type} [Group G] [AddCommGroup A] (D : Scale G)

structure Piece where
  H : Subgroup G
  [top : TopologicalSpace H]
  [tgroup : IsTopologicalGroup H]
  [shrink : ContractibleSpace H]
  b : ℕ
  neighborhood : ∀ m, {x : H | x.val ∈ D.U b m} ∈ 𝓝 (1:H)
attribute [local instance] Piece.top Piece.tgroup Piece.shrink

def Covered := ∀ s : Finset (G × G), ∃ P : D.Piece,
  ∀ a ∈ s, a.1 ∈ P.H ∧ a.2 ∈ P.H

variable {D}

theorem Piece.primitive (P : D.Piece) (W : D.Splitting) (F : Type) [Group F]
    (traces : ∀ l : Word D.K, val l = 1 → Nonempty (BaseTrace F D.constants l))
    (C : Cocycle G A) :
    ∃ f : G → A, ∀ x ∈ P.H, ∀ y ∈ P.H, f (x*y) = f x + f y + C.c x y := by
  obtain ⟨m,hm⟩ := W.local_primitive (C.small D) F D.constants traces (D.constant_prism C) P.b
  let L : Small P.H (Point C) := {
    U := {x : P.H | x.val ∈ D.U P.b m}
    f := fun x => ⟨W.primitive C.c x.val,x.val⟩
    nb := P.neighborhood m
    law := fun _ hx _ hy => Point.eq (hm _ hx _ hy) rfl }
  obtain ⟨s,hs,_⟩ := L.extend C.extension.p P.H.subtype (fun _ _ => rfl)
  have hs' (u : P.H) : (s u).x = u.val := hs u
  let f := Function.extend (Subtype.val : P.H → G) (fun x => (s x).z) (fun _ => 0)
  have eval (u : P.H) : f u.val = (s u).z := Subtype.val_injective.extend_apply _ _ _
  refine ⟨f,fun x hx y hy => ?_⟩
  let u : P.H := ⟨x,hx⟩
  let v : P.H := ⟨y,hy⟩
  change f (u*v).val = f u.val + f v.val + C.c u.val v.val
  rw [eval,eval,eval,map_mul,Point.mul_z,hs',hs']

theorem covered_primitive (cov : D.Covered) (W : D.Splitting) (F : Type) [Group F]
    (traces : ∀ l : Word D.K, val l = 1 → Nonempty (BaseTrace F D.constants l))
    (C : Cocycle G A) (s : Finset (G × G)) :
    ∃ f : G → A, ∀ a ∈ s, f (a.1*a.2) = f a.1 + f a.2 + C.c a.1 a.2 := by
  obtain ⟨P,hP⟩ := cov s
  obtain ⟨f,h⟩ := P.primitive W F traces C
  exact ⟨f,fun a ha => h _ (hP a ha).1 _ (hP a ha).2⟩
end FiniteOrderTools.Local.Scale
