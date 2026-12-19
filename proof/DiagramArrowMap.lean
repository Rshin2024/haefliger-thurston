import DiagramArrow

/-! The linear map determined by a comparison matrix and its action
under projection. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement
variable {I J K : Type} {A R : Type} [Ring A] [Ring R]
    {D : DGA A} {C : DGA R} {L : Shape D} {M : Shape C}
    {φ : Map L M} {h : I → ℕ} {l : J → ℕ} {n m r : ℕ}
    {X : Matrix L h} {Y : Matrix L l} {X' : Matrix M h} {Y' : Matrix M l}
    {x : I →₀ A} {y : J →₀ A} {g : I → J →₀ A}


namespace Arrow
variable (F : Arrow X Y)

def apply := applyRows F.row

lemma apply_col (i : I) (v : A) : F.apply (single i v) = act v (F.row i) := applyOne _ _ _

lemma basis (i : I) : F.apply (single i 1) = F.row i := applyBasis _ _

lemma right (x : I →₀ A) (v : A) : F.apply (act v x) = act v (F.apply x) :=
  applyAct _ _ _

lemma grade (a : x ∈ graded L h n) : F.apply x ∈ graded L l n := applyGrade F.deg a

lemma passes (x : I →₀ A) : Y.d (F.apply x) = F.apply (X.d x) := by
  obtain ⟨r,u⟩ := finite_depth h x
  exact apply_chain F.deg (fun i _ => F.chain i) u

def Projects (φ : Map L M) (G : Arrow X' Y') := ∀ i, φ.send (F.row i) = G.row i

lemma sends {G : Arrow X' Y'} (proj : F.Projects φ G) (x : I →₀ A) :
    φ.send (F.apply x) = G.apply (φ.send x) := by
  obtain ⟨r,u⟩ := finite_depth h x
  exact apply_sent (fun i _ => proj i) u

def ofMap (f : (I →₀ A) →+ (J →₀ A))
    (d : ∀ n, ∀ x ∈ graded L h n, f x ∈ graded L l n)
    (c : ∀ x, Y.d (f x) = f (X.d x))
    (e : ∀ x v, f (act v x) = act v (f x)) : Arrow X Y where
  row i := f (single i 1)
  deg i := d _ _ (single_degree L h rfl L.unit)
  chain i := by
    rw [c,Matrix.d,total_basis]
    apply column_eq
    intro j t
    rw [applyOne,←e,act_single,one_mul]

lemma ofMap_apply (f : (I →₀ A) →+ (J →₀ A)) (d c e) :
    (ofMap (X:=X) (Y:=Y) f d c e).apply = f := by
  apply AddMonoidHom.ext
  intro x
  apply column_eq
  intro i t
  rw [apply_col]
  change act _ (f (single i 1)) = _
  rw [←e,act_single,one_mul]

end Arrow
end HaefligerThurston.Wall
