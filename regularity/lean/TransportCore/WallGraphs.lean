import TransportCore.WallClusters

/-! The two graph sections have a controlled homotopy on actual
normalized chains if the vertex clusters satisfy the three tests. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

namespace Cluster
variable {C : Cluster G} {B : Cluster F} {Q : Menu P}

def Sends (B : Cluster F) (C : Cluster G) (f : F → G) :=
  ∀ k S, B.good k S → ∃ T, C.good (k+1) T ∧ ∀ x ∈ S, f x ∈ T

structure Graph (B : Cluster F) (C : Cluster G) (f : F →* G) (s : G → F) : Prop where
  proj : B.Sends C f
  lift : C.Sends B s
  mix : ∀ k S, B.good k S → ∃ T, B.good (k+1) T ∧ ∀ x ∈ S, s (f x) ∈ T ∧ x ∈ T

theorem induced_point {f : F → G} (e : B.Sends C f) {a : Normal F} (h : B.point Q k a) :
    C.point Q (k+1) (induced f a) := by
  obtain ⟨S,n,u,v,l,hl,bl,rfl⟩ := h
  obtain ⟨T,c,g⟩ := e k S u
  rw [induced_simplex]
  refine ⟨T,n,c,v.trans (Q.mono (Nat.le_succ _)),_,by rw [List.length_map,hl],?_,rfl⟩
  intro y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  exact g x (bl x hx)

theorem prism_point {f : F →* G} {s : G → F} (e : B.Graph C f s) {a : Normal F}
    (h : B.point Q k a) :
    Terms (B.point Q (k+1)) (P.w k) (prism (s ∘ f) id a) := by
  obtain ⟨S,n,u,v,l,hl,bl,rfl⟩ := h
  obtain ⟨T,c,g⟩ := e.mix k S u
  rw [simplex,prism_q,prism_word]
  have d := prism_size (s ∘ f) id (S:=T) l (fun x hx => g x (bl x hx))
  apply (d.enlarge (hl.le.trans ((Nat.succ_le_succ v).trans (Q.faces _)))).change
  rintro _ ⟨t,ht,r,rfl⟩
  exact ⟨T,n+1,c,(Nat.succ_le_succ v).trans (Q.plus _),t,by omega,r,rfl⟩

theorem Graph.covers {f : F →* G} {s : G → F} (e : B.Graph C f s)
    (a : ∀ y, f (s y) = y) (Q : Menu P) :
    Pool.Cover (sectionData f s a) (B.pool Q) (C.pool Q) where
  project _ _ h := induced_point e.proj h
  lift _ _ h := induced_point e.lift h
  cone _ _ h := prism_point e h

end Cluster
end FiniteOrderTools.Wall.Tuples
