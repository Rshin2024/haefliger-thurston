import WallCenterFiber

/-! The graded section, projection, and outer correction use only
the specified vertex sets. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {Z B G I J : Type} [Monoid Z] [Monoid B] [Monoid G]
    {h : I → ℕ} {l : J → ℕ} {n m k p r q : ℕ}

namespace Coords
variable {C : Coords Z B G} {X : Matrix (shape Z) h} {s : Mark X}
    {A : Contraction s} {x : Col I Z} {y : Normal B} {z : Col I G}
open SplitColumns
variable {V : Type} [AddCommGroup V]

variable {S : Test I G} {D : Cluster B} {T : Test I Z} {w f : ℕ}

variable {U : Set G} {a : B} {i : I} {u : Normal Z}

namespace Control
variable (c : C.Control A S D p r w f)
include c

lemma projection_cost (v : S.item h k n z) :
    Terms (D.entry (k+1) n) 1 (C.ontoBase s z) := by
  obtain ⟨i,x,j,_,⟨U,g,a⟩,q,rfl⟩ := v
  rw [onto_val]
  by_cases e : s.at0=i
  · subst i
    rw [single_eq_same]
    obtain ⟨V,d,v⟩ := c.project k U g
    rw [s.low0,zero_add] at q
    subst n
    exact Terms.single ⟨V,d,pushed_atom (fun u a => v ⟨u,a,rfl⟩) a⟩
  · rw [single_eq_of_ne e,map_zero];exact Terms.empty

lemma section_cost (v : D.entry k n y) :
    S.item h (k+1) n (C.liftBase s y) := by
  obtain ⟨U,g,l,e,d,rfl⟩ := v
  cases l with
  | nil => simp at e
  | cons b bs =>
    obtain ⟨V,t,q⟩ := c.section_ok k U g b (d b (List.mem_cons_self ..))
    rw [liftBase_val,stack_anchor]
    exact ⟨s.at0,_,n,c.root _,⟨V,t,
      pushed_atom (fun u a => q ⟨u,a,rfl⟩) ⟨_,e,d,rfl⟩⟩,by rw [s.low0,zero_add],rfl⟩

lemma outer_atom {x : Normal G} (t : n ≤ p) (g : S.cloud.good k U) (a : atom U n x) :
    Terms (S.cloud.entry (k+1) (n+1)) (Test.verticalCost p) (C.project.K x) := by
  obtain ⟨W,c,d⟩ := c.hull k U g
  have y : ∀ x ∈ U, C.split x ∈ (C.axes U ×ˢ (C.lower '' U)) :=
    fun x hx => ⟨⟨x,hx,rfl⟩,⟨x,hx,(C.proj x).symm⟩⟩
  have q : (Tensor.proj Z B).Controlled (C.axes U ×ˢ (C.lower '' U)) 2 :=
    (Projector.unit_control _).join (Projector.unit_control _)
  have t' := (q.K (Terms.single (pushed_atom y a))).enlarge (Test.vertical_dominates t)
  have b := induced_limited (T:=W) (f:=C.split.symm) (fun u h => d ⟨u,h,rfl⟩) t'
  rw [←Projector.Respects.K ((Tensor.proj Z B).respects_pull C.split),induce_back] at b
  exact b.relax fun _ e => ⟨W,c,e⟩

lemma outer_many (t : n ≤ p) (v : S.list h k n m z) :
    S.list h (k+1) (n+1) (m*Test.verticalCost p) (vertical C.project h z) := by
  apply v.map
  rintro _ ⟨i,b,j,a,⟨W,g,w⟩,e,rfl⟩
  rw [vertical,diag_single,AddMonoidHom.comp_apply]
  exact Test.on_one (S.weaken (Nat.le_succ _) a) (by omega)
    ((c.outer_atom (by omega) g w).signed _)

end Control
end Coords
end HaefligerThurston.Wall.Tuples
