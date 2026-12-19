import WallPassage

/-! Degree-zero maps of free right modules with arbitrary generator
types in the source and target. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement
variable {I J K : Type} {A R : Type} [Ring A] [Ring R]
    {D : DGA A} {C : DGA R} {L : Shape D} {M : Shape C}
    {φ : Map L M} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {X' : Matrix M h} {Y' : Matrix M l}
    {x : I →₀ A} {y : J →₀ A} {g : I → J →₀ A}


def applyRows (g : I → J →₀ A) : (I →₀ A) →+ (J →₀ A) :=
  liftAddHom fun i => actBy (g i)

lemma applyOne (g : I → J →₀ A) (i : I) (a : A) :
    applyRows g (single i a) = act a (g i) := liftAddHom_apply_single _ _ _

lemma applyBasis (g : I → J →₀ A) (i : I) :
    applyRows g (single i 1) = g i := by rw [applyOne,act_one]

lemma applyAct (g : I → J →₀ A) (x : I →₀ A) (a : A) :
    applyRows g (act a x) = act a (applyRows g x) := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i z _ _ _ ih =>
    rw [map_add,map_add,ih,map_add (applyRows g),map_add (act a),act_single,applyOne,
      applyOne,acted]

def SameDegree (L : Shape D) (h : I → ℕ) (l : J → ℕ) (g : I → J →₀ A) :=
  ∀ i, g i ∈ graded L l (h i)

def Agrees (X : Matrix L h) (Y : Matrix L l) (g : I → J →₀ A) (r : ℕ) :=
  ∀ i, h i < r → Y.d (g i) = applyRows g (X.row i)

lemma applyGrade (d : SameDegree L h l g) (a : x ∈ graded L h n) :
    applyRows g x ∈ graded L l n := by
  apply column_mem
  intro i p
  rw [applyOne]
  obtain ⟨v,e⟩ := degree_entry a i p
  have q := act_graded (d i) e
  rwa [Nat.add_sub_of_le v] at q

lemma apply_chain (d : SameDegree L h l g) (e : Agrees X Y g r)
    (a : x ∈ low A h r) : Y.d (applyRows g x) = applyRows g (X.d x) := by
  apply column_eq (Y.d.comp (applyRows g)) ((applyRows g).comp X.d)
  intro i p
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,applyOne,Matrix.d,total_right (d i),
    ←Matrix.d,e _ (low_iff.mp a i p),Matrix.d,total_single,map_add,
    applyOne,applyAct,add_comm]

lemma apply_same {g' : I → J →₀ A} (e : ∀ i, h i < r → g i = g' i)
    (a : x ∈ low A h r) : applyRows g x = applyRows g' x := by
  apply column_eq
  intro i p
  rw [applyOne,applyOne,e i (low_iff.mp a _ p)]

lemma apply_sent {g' : I → J →₀ R} (e : ∀ i, h i < r → φ.send (g i) = g' i)
    (a : x ∈ low A h r) : φ.send (applyRows g x) = applyRows g' (φ.send x) := by
  apply column_eq (φ.send.comp (applyRows g)) ((applyRows g').comp φ.send)
  intro i p
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,applyOne,Map.send_act,e _ (low_iff.mp a _ p),
    Map.send_single,applyOne]

structure Arrow (X : Matrix L h) (Y : Matrix L l) where
  row : I → J →₀ A
  deg : SameDegree L h l row
  chain : ∀ i, Y.d (row i) = applyRows row (X.row i)

end HaefligerThurston.Wall
