import PathsEvents

/-! The exact decomposition of one horizontal source. -/

noncomputable section
namespace HaefligerThurston.Paths.Events
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom liftAddHom liftAddHom_apply_single)
open scoped Classical

abbrev Index (I K : Type) := List Pos.Address × Key I K
abbrev Finite (I K M : Type) [Zero M] := Index I K →₀ M

variable {I K A M B : Type} [Ring A] [AddCommGroup M] [AddCommGroup B]
  {D : DGA A} {L : Shape D}

def unpack (I K M : Type) [AddCommGroup M] : Finite I K M →+ Pos.Row Pos.Address (Chain I K M) :=
  liftAddHom fun q => (singleAddHom q.1).comp (singleAddHom q.2)

def pack (I K M : Type) [AddCommGroup M] : Pos.Row Pos.Address (Chain I K M) →+ Finite I K M :=
  Pos.flatten _ _ _

lemma unpack_one (l : List Pos.Address) (p : Key I K) (z : M) :
    unpack I K M (single (l,p) z) = single l (single p z) := liftAddHom_apply_single _ _ _

lemma pack_eval (v : Pos.Row Pos.Address (Chain I K M)) (q : Index I K) :
    pack I K M v q = v q.1 q.2 := rfl

lemma pack_one (l : List Pos.Address) (p : Key I K) (z : M) :
    pack I K M (single l (single p z)) = single (l,p) z := Finsupp.uncurry_single _ _ _

lemma pack_unpack (x : Finite I K M) : pack I K M (unpack I K M x) = x := by
  apply each_eq ((pack I K M).comp (unpack I K M)) (AddMonoidHom.id _)
  rintro ⟨l,p⟩ _
  rw [AddMonoidHom.comp_apply,unpack_one,pack_one];rfl

lemma unpack_pack (x : Pos.Row Pos.Address (Chain I K M)) : unpack I K M (pack I K M x) = x := by
  apply each_eq ((unpack I K M).comp (pack I K M)) (AddMonoidHom.id _)
  intro l _
  refine each_eq (v:=x l) (((unpack I K M).comp (pack I K M)).comp (singleAddHom l))
    (singleAddHom l) ?_
  intro p _
  change unpack _ _ _ (pack _ _ _ (single l (single p _))) = single l (single p _)
  rw [pack_one,unpack_one]

def install (l : List Pos.Address) : Chain I K M →+ Finite I K M :=
  (pack I K M).comp (singleAddHom l)

lemma install_one (l : List Pos.Address) (p : Key I K) (z : M) :
    install l (single p z) = single (l,p) z := pack_one _ _ _

def position (p : Key I K) (z : M) : Raw Pos.Address →+ Finite I K M :=
  (pack I K M).comp (Pos.attach (single p z))

lemma position_one (p : Key I K) (z : M) (l : List Pos.Address) :
    position p z (word l) = single (l,p) z := by
  rw [position,AddMonoidHom.comp_apply,Pos.attach_word,pack_one]

def regular (L : Shape D) : Left L A where
  d := D.d
  grade := L.grade
  act := AddMonoidHom.mul
  unit := one_mul
  assoc := mul_assoc
  square := D.square
  leibniz := D.Leibniz
  bottom := L.bottom
  down := L.down
  product := L.mul

variable (E : Alphabet L K) (W : Left L M) (keep : I → Prop)

def live (keep : I → Prop) (q : Index I K) :=
  q.1 ≠ [] ∧ Safe keep (vertices q.2) ∧ keep (last q.2)

def height (q : Index I K) := q.1.length-1 + E.wt q.2

def paths (q : Index I K) (z : M) :=
  E.first W I (single q.2 z) + E.rest keep (single q.2 z)

def horizontal (q : Index I K) (z : M) :=
  position q.2 z (Cube.ordinary Pos.Address (word q.1)) +
    sign _ (q.1.length+1) (install q.1 (paths E W keep q z))

def localD : Finite I K M →+ Finite I K M :=
  (pack I K M).comp ((Pos.step Pos.Address (E.boundary W keep)).comp (unpack I K M))

lemma local_one (l : List Pos.Address) (p : Key I K) (z : M) :
    localD E W keep (single (l,p) z) =
    horizontal E W keep (l,p) z +
      single (l,p) (sign _ (l.length+1+E.wt p) (W.d z)) := by
  have f : single l (sign (Chain I K M) (E.wt p) (single p (W.d z))) =
      sign _ (E.wt p) (single l (single p (W.d z))) :=
    sign_natural (E.wt p) (singleAddHom l) _
  rw [localD,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,unpack_one,Pos.step_single,
    Alphabet.boundary,AddMonoidHom.add_apply,AddMonoidHom.add_apply,AddMonoidHom.comp_apply,
    post_single,E.parity_single,Finsupp.single_add,f,map_add,map_add,map_add,sign_natural,sign_natural,
    sign_natural,pack_one,←add_assoc]
  have a : single (l,p) (sign M (l.length+1+E.wt p) (W.d z)) =
      sign _ (l.length+1) (sign _ (E.wt p) (single (l,p) (W.d z))) := by
    change singleAddHom _ _ = _
    rw [sign_natural,signs];rfl
  rw [a]
  rfl

lemma local_live {q : Index I K} (a : live keep q) (z : M) :
    localD E W keep (single q z) =
      horizontal E W keep q z + single q (sign _ (height E q) (W.d z)) := by
  obtain ⟨l,p⟩ := q
  have e := List.length_pos_iff.mpr a.1
  change 0 < l.length at e
  rw [local_one,show l.length+1+E.wt p=height E (l,p)+1+1 by
    change _ = l.length-1+E.wt p+1+1;omega,sign_succ,sign_succ,neg_neg]

lemma local_square {u : Finite I K M} (a : u ∈ held M (live keep)) :
    localD E W keep (localD E W keep u) = 0 := by
  refine each_eq (v:=u) ((localD E W keep).comp (localD E W keep)) 0 ?_
  rintro ⟨l,p⟩ m
  rw [AddMonoidHom.comp_apply,localD,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,unpack_pack,unpack_one,
    Pos.step_square,map_zero,AddMonoidHom.zero_apply]
  intro r
  by_cases g : r=l
  · rw [g,Finsupp.single_eq_same]
    exact E.boundary_sq W keep (held_single (i:=p) (P:=fun x => Safe keep (vertices x) ∧ keep (last x))
      (a _ m).2 _)
  rw [Finsupp.single_eq_of_ne g,map_zero,map_zero]

end HaefligerThurston.Paths.Events
