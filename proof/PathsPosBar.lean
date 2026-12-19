import PathsPosOrbit

/-!
# The stage laws of actual subdivided bar labels

Any sublist-closed predicate on the object lists is allowed.
For example, retain witnesses in an old Euclidean flag. The incidence
hypothesis only concerns differences of stages within one list.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {I K M A : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N R c : ℕ} {keep : I → Prop} {lev : I → ℕ}
  {allowedPath : List I → Prop} {i j n r : ℕ} {p : Key I K}

structure Domain (lev : I → ℕ) (allowedPath : List I → Prop) (c : ℕ) : Prop where
  inherits : ∀ {xs ys}, ys.Sublist xs → allowedPath xs → allowedPath ys
  near : ∀ {xs}, allowedPath xs → ∀ x ∈ xs, ∀ y ∈ xs, Near c (lev x) (lev y)

def allowed (keep : I → Prop) (allowedPath : List I → Prop) (p : Key I K) :=
  Safe keep (vertices p) ∧ keep (last p) ∧ allowedPath (vertices p)

lemma Domain.boundary {z : M} (g : Domain lev allowedPath c) (t : allowed keep allowedPath p)
    {q : Key I K} (e : q ∈ (E.boundary W keep (single p z)).support) :
    Near c (lev p.1) (lev q.1) ∧ allowed keep allowedPath q := by
  obtain ⟨b,y⟩ := E.boundary_inside W t.2.1 z q e
  exact ⟨g.near t.2.2 p.1 List.mem_cons_self q.1 (b.subset List.mem_cons_self),
    t.1.sublist b,y,g.inherits b t.2.2⟩

lemma band_zero_iff (lev : I → ℕ) (k : ℕ) (u : I →₀ M) (i : I) :
    band lev k 0 u i = if k=lev i then u i else 0 := by
  rw [band_apply,show Near 0 k (lev i) ↔ k=lev i by rw [Near];omega];split_ifs <;> rfl

lemma band_single (lev : I → ℕ) (k : ℕ) (i : I) (x : M) :
    band lev k 0 (single i x) = if k=lev i then single i x else 0 := by
  apply Finsupp.ext
  intro j
  rw [band_zero_iff]
  by_cases e : j=i
  · subst j;split <;> rfl
  rw [Finsupp.single_eq_of_ne e,ite_self];split
  · exact (Finsupp.single_eq_of_ne e).symm
  · rfl

lemma band_support (lev : I → ℕ) (k : ℕ) (u : I →₀ M) {i : I}
    (e : i ∈ (band lev k 0 u).support) : k=lev i ∧ i ∈ u.support := by
  rw [Finsupp.mem_support_iff,band_zero_iff] at e
  split at e
  · exact ⟨by assumption,Finsupp.mem_support_iff.mpr e⟩
  exact False.elim (e rfl)

namespace Price
variable (P : Price E W N R)

def barItem (lev : I → ℕ) (keep : I → Prop) (allowedPath : List I → Prop)
    (i n : ℕ) (u : Chain I K M) :=
  P.Token E.wt n u ∧ n ≤ N ∧
    ∀ p ∈ u.support, lev p.1=i ∧ allowed keep allowedPath p

lemma bar_part {u : Chain I K M} (a : P.barItem lev keep allowedPath i n u) (k : ℕ) :
    band (source lev) k 0 u = if k=i then u else 0 := by
  apply Finsupp.ext
  intro p
  rw [band_zero_iff]
  by_cases e : p ∈ u.support
  · rw [source,(a.2.2 p e).1];split <;> rfl
  rw [Finsupp.notMem_support_iff.mp e,ite_self];split
  · exact (Finsupp.notMem_support_iff.mp e).symm
  rfl

lemma bar_legal {u : Chain I K M} (a : P.barItem lev keep allowedPath i n u) :
    u ∈ legal K M keep :=
  fun p e => ⟨(a.2.2 p e).2.1,(a.2.2 p e).2.2.1⟩

lemma bar_step (g : Domain lev allowedPath c) {u : Chain I K M}
    (a : P.barItem lev keep allowedPath i (n+1) u) :
    Terms (fun b => ∃ j, Near c i j ∧ P.barItem lev keep allowedPath j n b)
      ((2*N+2)*R) (E.boundary W keep u) := by
  obtain ⟨⟨p,z,d,h,w,rfl⟩,l,s⟩ := a
  by_cases t : z=0
  · rw [t,Finsupp.single_zero,map_zero];exact Terms.empty
  obtain ⟨rfl,r⟩ := s p (by rw [Finsupp.mem_support_iff,Finsupp.single_eq_same];exact t)
  have m := P.boundary_price_one keep h p (w.le.trans l)
  rw [w,Nat.add_sub_cancel] at m
  apply on_support m
  rintro _ ⟨q,y,k,v,f,rfl⟩
  refine ⟨_,_,rfl,fun eq => ?_⟩
  obtain ⟨b,r⟩ := g.boundary r eq
  refine ⟨_,b,⟨q,y,k,v,f,rfl⟩,by omega,?_⟩
  intro a e
  rw [Finset.mem_singleton.mp (Finsupp.support_single_subset e)]
  exact ⟨rfl,r⟩

def Atomic (P : Price E W N R) :=
  ∃ e : M →+ M →₀ ℤ, ∀ n z, P.mark n z → e z = Pos.symbol z

lemma split_bar (a : P.Atomic) (lev : I → ℕ) (keep : I → Prop) (allowedPath : List I → Prop)
    (i n : ℕ) : Pos.Splits (P.barItem lev keep allowedPath i n) (P.barItem lev keep allowedPath i n)
      ((2*N+2)*R) := by
  obtain ⟨e,b⟩ := a
  apply Pos.splits_of_basis (Nat.mul_pos (by omega) P.pos) (Pos.groupBy _ e)
  rintro _ ⟨⟨p,z,d,h,_,rfl⟩,_⟩
  exact Pos.groupBy_symbol _ (b d z h)

def stage (keep : I → Prop) (a : P.Atomic) (g : Domain lev allowedPath c) : Pos.Stage (Chain I K M) where
  d := E.boundary W keep
  part k := band (source lev) k 0
  reach := c
  fee := (2*N+2)*R
  item := P.barItem lev keep allowedPath
  face := P.barItem lev keep allowedPath
  relax _ _ _ := id
  exactPart _ _ _ h := P.bar_part h
  square _ _ _ h := E.boundary_sq W keep (P.bar_legal h)
  bottom _ _ h := E.boundary_bottom W keep (P.token_mem E.wt (Terms.single h.1))
  descend _ _ _ h := P.bar_step g h
  split := P.split_bar a lev keep allowedPath

end Price

namespace Plots
open Diagram
open scoped Diagram

variable {G H A B : Type} [Monoid G] [Monoid H] [Monoid A] [Monoid B]
  {π : G →* A} {ρ : H →* B}

lemma atomic (f : Morph π ρ) (N : ℕ) : (price f N).Atomic :=
  ⟨Pos.orbitBasis ρ,fun _ _ h => Pos.basis_mark ρ h⟩

end Plots
end HaefligerThurston.Paths
