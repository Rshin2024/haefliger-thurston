import CutRun
import GridIdentity

/-! An elementary homotopy and its fixed summands on the ambient
left module. The concrete instance uses the finite graph operations. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

structure Division {A M : Type} [Ring A] [AddCommGroup M] {D : DGA A}
    {L : Shape D} (W : Left L M) (B : Type) [Fintype B] where
  H : M →+ M
  S : B → M →+ M
  rises : ∀ {k z}, z ∈ W.grade k → H z ∈ W.grade (k+1)
  level : ∀ b, ∀ {k z}, z ∈ W.grade k → S b z ∈ W.grade k
  formula : ∀ z, W.d (H z) + H (W.d z) = z - ∑ b, S b z

variable [Fintype B]

open Diagram in
def spatial {G T Ω : Type} [Group G] [Monoid T] {π : G →* T} [Nonempty B]
    (E : Grid.Evaluation Ω G) (e : Function.Injective π) (s : Grid.Selectors Ω B) (b : B) :
    Division (vertical π) B where
  H := s.track E e
  S := s.slice E e b
  rises := s.path_degree E e
  level i _ _ a := s.slice_degree E e b i a
  formula := s.full E e b

namespace Division
variable (P : Division W B)

def liftH (h : I → ℕ) : Col B I M →+ Col B I M :=
  liftAddHom fun x => (singleAddHom x).comp ((sign M (degree h x)).comp P.H)

lemma liftH_one (h : I → ℕ) (l : List B) (i : I) (z : M) :
    P.liftH h (single (l,i) z) = single (l,i) (sign _ (l.length+h i) (P.H z)) :=
  liftAddHom_apply_single _ _ _

def insert (I : Type) (b : B) : Col B I M →+ Col B I M :=
  liftAddHom fun x => (singleAddHom (b::x.1,x.2)).comp (P.S b)

lemma insert_one (b : B) (l : List B) (i : I) (z : M) :
    P.insert I b (single (l,i) z) = single (b::l,i) (P.S b z) :=
  liftAddHom_apply_single _ _ _

def totalH (h : I → ℕ) := P.liftH h + ∑ b, P.insert I b

lemma totalH_val (h : I → ℕ) (x : Col B I M) :
    P.totalH h x = P.liftH h x + ∑ b, P.insert I b x := by
  rw [totalH,AddMonoidHom.add_apply]
  exact congrArg _ (map_sum (AddMonoidHom.eval x) _ _)

lemma totalH_one (h : I → ℕ) (l : List B) (i : I) (z : M) :
    P.totalH h (single (l,i) z) =
      single (l,i) (sign _ (l.length+h i) (P.H z)) + ∑ b, single (b::l,i) (P.S b z) := by
  simp only [totalH_val,liftH_one,insert_one]

def retreat (X : Matrix L h) : Retreat (complex W X B) where
  h := P.totalH h
  J := ⊥
  stable x e := by rw [AddSubgroup.mem_bot.mp e,map_zero];exact AddSubgroup.zero_mem _
  off x e := by rw [AddSubgroup.mem_bot.mp e,map_zero]

end Division
end HaefligerThurston.Cut
