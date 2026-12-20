import TelescopePlace
import GridPrismWidth

/-! The tensor of ordered cut lists and columns, augmented by
the empty list and natural in the coefficient group. -/
noncomputable section
namespace HaefligerThurston.Cut
open Wall Paths Refinement Refinement.Tuples Finsupp Telescope
variable {I B A M N : Type} [Ring A] [AddCommGroup M] [AddCommGroup N]
    {D : DGA A} {L : Shape D} {h : I → ℕ} {n m k r : ℕ}
    {X : Matrix L h} {W : Left L M} {l : List B} {i : I}

abbrev All (B I : Type) := List B × I
abbrev Col (B I : Type) (M : Type) [Zero M] := All B I →₀ M

abbrev line (l : List B) : (I →₀ M) →+ Col B I M := place (Prod.mk l)

def cross : Raw B →+ (I →₀ M) →+ Col B I M := FreeAbelianGroup.lift line

lemma cross_word (l : List B) : (cross (M:=M) (I:=I)) (word l) = line l :=
  FreeAbelianGroup.lift_apply_of _ _

lemma line_one (l : List B) (i : I) (a : M) :
    line l (single i a) = single (l,i) a := place_one _ _ _

lemma line_get (l : List B) (x : I →₀ M) (i : I) : line l x (l,i) = x i :=
  place_at (fun _ _ e => (Prod.mk.inj e).2) x i

lemma line_diff {l t : List B} (e : t ≠ l) (x : I →₀ M) (i : I) : line l x (t,i) = 0 :=
  place_off _ _ (fun _ a => e (Prod.mk.inj a).1)

lemma cross_right (u : Raw B) (x : I →₀ A) (a : A) :
    act a (cross u x) = cross u (act a x) := by
  induction u using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ t => simp only [map_neg,AddMonoidHom.neg_apply,t]
  | add _ _ t v => simp only [map_add,AddMonoidHom.add_apply,t,v]
  | of l =>
    rw [show FreeAbelianGroup.of l = word l from rfl,cross_word]
    exact (place_right (Prod.mk l) a x).symm

lemma cross_attach (W : Left L M) (u : Raw B) (x : I →₀ A) (a : M) :
    W.attach (cross u x) a = cross u (W.attach x a) := by
  induction u using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ t => simp only [map_neg,AddMonoidHom.neg_apply,t]
  | add _ _ t v => simp only [map_add,AddMonoidHom.add_apply,t,v]
  | of l =>
    rw [show FreeAbelianGroup.of l = word l from rfl,cross_word,cross_word]
    exact place_attach W (Prod.mk l) _ _

def degree (h : I → ℕ) (p : All B I) := p.1.length + h p.2

def row (X : Matrix L h) (p : All B I) : Col B I A :=
  cross (faces p.1) (single p.2 1) + line p.1 (sign _ p.1.length (X.row p.2))

end HaefligerThurston.Cut
