import DiagramLinkCost
import BridgeSurviving

/-! From the surviving normalized terms of a chain to an occurrence
estimate before the lift. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Wall Wall.Pool Wall.Tuples Wall.Tuples.Bridge
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {I J G A : Type} [Group G] [Monoid A] {π : G →* A}
    {s : Style π} {C : Cluster G} {h : I → ℕ} {l : J → ℕ}
    {p M k m n r : ℕ} {S : Set I} {T : Set J} {x : Tensor.Col I G}
    {u : Matrix (Wall.Tuples.shape G) h} {v : Matrix (Wall.Tuples.shape G) l}


def entry (x : Tensor.Col I G) := ∃ i v, x = Finsupp.single i (simplex v)

omit [Group G] in
lemma pure_entry : pure (entry (I:=I) (G:=G)) := fun _ a => a

def Occurs (C : Cluster G) (S : Set I) (x : Tensor.Col I G) :=
  ∀ t ∈ (pack x).support, t.1 ∈ S ∧ ∃ U, C.good 0 U ∧ ∀ g ∈ t.2.val, g ∈ U

def retain (S : Set I) (a : ∀ i ∈ S, h i ≤ p) : Labels h p where
  ok _ i := i ∈ S
  weaken _ e := e
  height h := a _ h

lemma fits_input (a : ∀ i ∈ S, h i ≤ p)
    (q : x ∈ graded (Wall.Tuples.shape G) h n) (e : n ≤ p+1)
    (f : Terms entry m x) (w : m ≤ M) (b : Occurs C S x) (k : ℕ) :
    (C.pool (poly M)).packet (retain S a) (k+(p+1)) x := by
  have v : m*1 ≤ (pricing M).w (k+(p+1)) := by
    have g : M ≤ (pricing M).w 0 :=
      (show M ≤ M+2 by omega).trans (Nat.le_self_pow (by decide : (2:ℕ)^0+2^0≠0) _)
    rw [mul_one]
    exact (w.trans g).trans ((pricing M).mono (Nat.zero_le _))
  apply Terms.enlarge _ v
  apply active_map pure_entry f (AddMonoidHom.id _)
  intro t ht _
  obtain ⟨hi,U,c,g⟩ := b t ht
  have r := full_mem (full_grade q) ht
  have d := List.length_pos_iff.mpr t.2.property.1
  have u : t.2.val.length-1 ≤ (poly M).depth (k+(p+1)) :=
    (show t.2.val.length-1 ≤ k+(p+1) by omega).trans Nat.lt_two_pow_self.le
  exact Terms.single ⟨t.1,_,hi,⟨U,_,C.weaken (Nat.zero_le _) c,u,t.2.val,by omega,g,rfl⟩,rfl⟩

end HaefligerThurston.Diagram
