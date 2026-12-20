import PathsEventsStep

/-!
# The universal coefficient column of a positioned path

Use the regular left module and coefficient one. The action on an
arbitrary left module then recovers the full horizontal part. No
choice of vertical representatives enters this column.
-/

noncomputable section
namespace HaefligerThurston.Paths.Events
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

variable {I K A M B : Type} [Ring A] [AddCommGroup M] [AddCommGroup B]
  {D : DGA A} {L : Shape D}
  (E : Alphabet L K) (W : Left L M) (keep : I → Prop)

lemma length_map (f : M →+ B) (v : Chain I K M) :
    E.lengthSign I B (post I K f v) = post I K f (E.lengthSign I M v) := by
  apply each_eq ((E.lengthSign I B).comp (post I K f)) ((post I K f).comp (E.lengthSign I M))
  intro p _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,post_single,E.lengthSign_single,
    E.lengthSign_single,sign_natural,post_single]

lemma rest_map (f : M →+ B) (v : Chain I K M) :
    E.rest keep (post I K f v) = post I K f (E.rest keep v) := by
  rw [E.rest_eq,E.rest_eq,E.inner_post,E.arrows_post,length_map,map_add]

def atValue (W : Left L M) (z : M) : A →+ M := (AddMonoidHom.eval z).comp W.act

lemma at_one (z : M) : atValue W z 1 = z := W.unit z

lemma first_map (p : Key I K) (z : M) :
    post I K (atValue W z) (E.first (regular L) I (single p 1)) =
      E.first W I (single p z) := by
  obtain ⟨i,_|⟨⟨k,j⟩,xs⟩⟩ := p
  · change post I K _ (E.first _ I (root K i 1)) = E.first W I (root K i z)
    rw [E.first_root,E.first_root,map_zero]
  change post I K _ (E.first _ I (single (step i k (j,xs)) 1)) =
    E.first W I (single (step i k (j,xs)) z)
  rw [←E.prepend_single,←E.prepend_single,E.first_prepend,E.first_prepend,
    post_single,post_single,post_single]
  change single _ (atValue W z (E.atom k*1)) = _
  rw [mul_one];rfl

lemma paths_map (q : Index I K) (z : M) :
    post I K (atValue W z) (paths E (regular L) keep q 1) = paths E W keep q z := by
  rw [paths,paths,map_add,first_map,← rest_map,post_single,at_one]

lemma install_map (l : List Pos.Address) (v : Chain I K A) (z : M) :
    W.atCoeff z (install l v) = install l (post I K (atValue W z) v) := by
  apply each_eq ((W.atCoeff z).comp (install l)) ((install l).comp (post I K (atValue W z)))
  intro p _
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,install_one,W.atCoeff_single,
    post_single,install_one];rfl

lemma position_map (p : Key I K) (z : M) (x : Raw Pos.Address) :
    W.atCoeff z (position p 1 x) = position p z x := by
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | add _ _ a b => simp only [map_add,a,b]
  | neg _ a => simp only [map_neg,a]
  | of l =>
    change W.atCoeff z (position _ _ (word l)) = position _ _ (word l)
    rw [position_one,W.atCoeff_single,position_one,W.unit]

def column (q : Index I K) := horizontal E (regular L) keep q 1

lemma column_action (q : Index I K) (z : M) :
    W.attach (column E keep q) z = horizontal E W keep q z := by
  change W.atCoeff z (column E keep q) = _
  rw [column,horizontal,horizontal,map_add,position_map,sign_natural,install_map,paths_map]

lemma column_eq {q : Index I K} (e : live keep q) :
    column E keep q = localD E (regular L) keep (single q 1) := by
  rw [local_live E _ _ e,show (regular L).d 1 = 0 from D.d_one,map_zero,
    Finsupp.single_zero,add_zero];rfl

def row (q : Index I K) : Index I K →₀ A := if live keep q then column E keep q else 0

lemma row_eq {q : Index I K} (e : live keep q) : row E keep q = column E keep q := ite_eq_left e

lemma row_action {q : Index I K} (e : live keep q) (z : M) :
    W.attach (row E keep q) z = horizontal E W keep q z := by
  rw [row_eq E keep e,column_action]

end HaefligerThurston.Paths.Events
