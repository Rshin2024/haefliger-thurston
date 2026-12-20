import FourierCenterControl
/-!
# Transport of a based contraction by a monoid equivalence

The matrix and homotopy are fixed before any admissibility tests.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Center.Change
open Wall Wall.Tuples Finsupp
open HaefligerThurston.Refinement.Tuples
variable {A G I : Type} [Monoid A] [Monoid G] {h : I → ℕ}
    (f : A ≃* G) {X : Matrix (shape A) h} {s : Mark X}

lemma inverse (z : I →₀ Normal A) :
    (push f.symm.toMonoidHom).send ((push f.toMonoidHom).send z) = z := by
  ext i
  rw [Map.send_coeff,Map.send_coeff]
  exact induce_back f.toEquiv (z i)

lemma forward (z : I →₀ Normal G) :
    (push f.toMonoidHom).send ((push f.symm.toMonoidHom).send z) = z :=
  inverse f.symm z

lemma port (X : Matrix (shape A) h) :
    (X.change (push f.toMonoidHom)).Port X (push f.symm.toMonoidHom) :=
  fun i => inverse f (X.row i)

def mark (s : Mark X) := s.along (X.changed (push f.toMonoidHom))

lemma push_base (s : Mark X) :
    (push f.toMonoidHom).send s.base = (mark f s).base := by
  rw [Mark.base,Map.send_single,map_one];rfl

lemma back_base (s : Mark X) :
    (push f.symm.toMonoidHom).send (mark f s).base = s.base := by
  rw [←push_base,inverse]

lemma back_eps (s : Mark X) (z : I →₀ Normal G) :
    s.eps ((push f.symm.toMonoidHom).send z) = (mark f s).eps z := by
  rw [Mark.eps,weight_val,Map.send_coeff,(push f.symm.toMonoidHom).eps]
  rfl

def contract (c : Contraction s) : Contraction (mark f s) where
  H := (push f.toMonoidHom).send.comp (c.H.comp (push f.symm.toMonoidHom).send)
  degree a := (push f.toMonoidHom).send_graded (c.degree ((push f.symm.toMonoidHom).send_graded a))
  base := by rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,back_base,c.base,map_zero]
  contraction z := by
    let X' := X.change (push f.toMonoidHom)
    simp only [AddMonoidHom.comp_apply]
    rw [←X.passes X' _ (X.changed (push f.toMonoidHom)) _,
      X'.passes X _ (port f X) _,←map_add,c.contraction,map_sub,map_zsmul,
      push_base,back_eps,forward]

lemma contract_apply (c : Contraction s) (z : I →₀ Normal G) :
    (contract f c).H z =
      (push f.toMonoidHom).send (c.H ((push f.symm.toMonoidHom).send z)) := rfl

end HaefligerThurston.Fourier.Center.Change
