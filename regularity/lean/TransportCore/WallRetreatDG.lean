import TransportCore.WallCorrection
import TransportCore.WallTransfer

/-! Projection homotopies on the coefficient columns with the
generator-degree signs. -/
noncomputable section
namespace FiniteOrderTools.Wall.Tuples
open FiniteOrderTools.Refinement.Tuples
variable {F G I : Type} [Monoid F] [Monoid G] {h : I → ℕ}

variable {P : Price} {k j n r p : ℕ}

open Finsupp FiniteOrderTools.Refinement
variable {v : I →₀ Normal G}
namespace SplitColumns
variable (F : Projector G) (h : I → ℕ) (X : Matrix (shape G) h)


def image (F : Projector G) (I : Type) : AddSubgroup (I →₀ Normal G) :=
  pieces (fun _ => F.fixed)

def restricts (F : Projector G) (X : Matrix (shape G) h) :=
  ∀ x ∈ image F I, X.d x ∈ image F I

def vertical : (I →₀ Normal G) →+ (I →₀ Normal G) :=
  diag (fun i => (sign (Normal G) (h i)).comp F.K)

def reapply : (I →₀ Normal G) →+ (I →₀ Normal G) :=
  diag (fun _ => F.p)

lemma v_entry (x : I →₀ Normal G) (i : I) :
    vertical F h x i = sign _ (h i) (F.K (x i)) := diag_coeff _ _ _

lemma r_entry (x : I →₀ Normal G) (i : I) :
    reapply F x i = F.p (x i) := diag_coeff _ _ _

lemma r_in (x : I →₀ Normal G) : reapply F x ∈ image F I := by
  intro i
  rw [r_entry]; exact F.fixed_map _

lemma v_off (e : v ∈ image F I) : vertical F h v = 0 := by
  ext i
  rw [v_entry,F.K_off (piece_value e i),map_zero,zero_apply]

lemma v_low (e : v ∈ low (Normal G) h n) :
    vertical F h v ∈ low (Normal G) h n := diag_low _ e

lemma v_up (e : v ∈ graded (shape G) h n) :
    vertical F h v ∈ graded (shape G) h (n+1) := by
  intro i
  rw [v_entry]
  by_cases a : v i = 0
  · rw [a,map_zero,map_zero];exact AddSubgroup.zero_mem _
  · obtain ⟨l,k⟩ := degree_entry e i (mem_support_iff.mpr a)
    rw [part,ite_eq_left (by omega),show n+1-h i=n-h i+1 by omega]
    exact sign_mem _ (F.K_degree k)

lemma v_equation (v : I →₀ Normal G) :
    primary (ringData G) h (vertical F h v) + vertical F h (primary (ringData G) h v) =
      v - reapply F v := by
  ext i
  rw [add_apply,sub_apply,p_coeff,v_entry,v_entry,p_coeff,r_entry,
    sign_natural _ (ringData G).d,sign_natural _ F.K,sign_twice,sign_twice]
  exact F.K_equation_all _

def complex (X : Matrix (shape G) h) : Differential (I →₀ Normal G) := ⟨X.d,X.square⟩

def move (F : Projector G) (X : Matrix (shape G) h) (e : restricts h F X) :
    Retreat (complex h X) where
  h := vertical F h
  J := image F I
  stable := e
  off _ a := v_off F h a

end SplitColumns
end FiniteOrderTools.Wall.Tuples
