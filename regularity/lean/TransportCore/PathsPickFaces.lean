import TransportCore.PathsPick

/-!
# Horizontal faces of an ordered selection

The auxiliary edge remembers all source arrows until a selected
vertex. Omitting that vertex composes the edge, including at the
last vertex where the right module is used.
-/

noncomputable section
namespace FiniteOrderTools.Paths
open Wall Refinement Finsupp Refinement.Tuples
open scoped Classical

variable {I J K M V A : Type} [AddCommGroup M] [AddCommGroup V] [Ring A]
  {D : DGA A} {L : Shape D}

lemma eq_words {P : List I → Prop} {z : Raw I} (hz : z ∈ words P) (f g : Raw I →+ V)
    (e : ∀ xs, P xs → f (word xs) = g (word xs)) : f z = g z := by
  apply eq_of_span _ hz
  rintro _ ⟨xs,hx,rfl⟩
  exact e xs hx

namespace Alphabet
variable (E : Alphabet L K) (W : Left L M) (π : J → I) (keep : J → Prop)

def slide (j : J) (a : A) : Raw J →+ Chain I K M →+ Chain J K M :=
  FreeAbelianGroup.lift fun ys => E.via π keep j ys a

def pull : Raw J →+ Chain I K M →+ Chain J K M :=
  FreeAbelianGroup.lift (E.pick W π keep)

lemma slide_word (j : J) (a : A) (ys : List J) :
    E.slide (M:=M) π keep j a (word ys) = E.via π keep j ys a :=
  FreeAbelianGroup.lift_apply_of _ _

lemma pull_word (ys : List J) :
    E.pull W π keep (word ys) = E.pick W π keep ys := FreeAbelianGroup.lift_apply_of _ _

lemma first_slide (j : J) (u : Chain I K M) (q : Raw J) :
    E.first W J (E.slide π keep j 1 q u) = E.pull W π keep q u := by
  induction q using FreeAbelianGroup.induction_on with
  | zero => simp
  | add _ _ e f => simp only [map_add,AddMonoidHom.add_apply,e,f]
  | neg _ e => simp only [map_neg,AddMonoidHom.neg_apply,e]
  | of ys =>
    rw [show FreeAbelianGroup.of ys = word ys from rfl,E.slide_word,E.pull_word,E.pick_eq W π keep j]

lemma slide_cons {y : J} {p : Key I K} (e : π y = p.1) (j : J) (a : A)
    (z : M) (q : Raw J) :
    E.slide π keep j a (Tuples.prepend y q) (single p z) =
      E.prepend j a (E.slide π keep y 1 q (single p z)) := by
  induction q using FreeAbelianGroup.induction_on with
  | zero => simp
  | add _ _ e f => simp only [map_add,AddMonoidHom.add_apply,e,f]
  | neg _ e => simp only [map_neg,AddMonoidHom.neg_apply,e]
  | of ys =>
    rw [show FreeAbelianGroup.of ys = word ys from rfl,Tuples.prepend_word,E.slide_word,
      E.slide_word,E.via_hit π keep e]

lemma slide_miss {i : I} {ys : List J} (e : ∀ y ∈ ys, π y ≠ i) (j : J) (a b : A)
    (v : Chain I K M) :
    E.slide π keep j a (faces ys) (E.prepend i b v) =
      E.slide π keep j (b*a) (faces ys) v := by
  refine eq_words (faces_words ys) ((E.slide π keep j a).flip (E.prepend i b v))
    ((E.slide π keep j (b*a)).flip v) ?_
  intro us h
  change E.slide π keep j a (word us) (E.prepend i b v) = E.slide π keep j (b*a) (word us) v
  rw [E.slide_word,E.slide_word,E.via_skip π keep (fun y hy => e y (h.mem hy))]

lemma inner_gate (j : J) (z : M) : E.inner keep (gate K keep j z) = 0 := by
  unfold gate
  split
  · rw [E.inner_root]
  · simp

lemma inner_via_nil (j : J) (a : A) (v : Chain I K M) :
    E.inner keep (E.via π keep j [] a v) = 0 := by
  induction v using E.induction generalizing a with
  | zero => simp
  | add _ _ b c => simp only [map_add,b,c,zero_add]
  | start i z => rw [E.via_nil_root,map_zsmul,E.inner_gate,smul_zero]
  | cons i l u ih => rw [E.via_nil_prepend,ih]

lemma inner_via {h : I → ℕ} {p : Key I K} {j : J} {ys : List J}
    (s : Strict h (vertices p)) (e : Align h π (vertices p) ys)
    (t : Safe keep (j::ys)) (a : A) (z : M) :
    E.inner keep (E.via π keep j ys a (single p z)) =
      -E.slide π keep j a (faces ys) (single p z) := by
  induction ys generalizing j a p with
  | nil => rw [E.inner_via_nil,faces_nil,map_zero,AddMonoidHom.zero_apply,neg_zero]
  | cons y ys ih =>
    rcases p with ⟨i,l⟩
    induction l generalizing a i with
    | nil =>
      have w : π y = (i,([] : List (K × I))).1 := List.mem_singleton.mp e.head
      rw [E.via_hit π keep w,E.inner_prepend,E.fuse_via π keep (t.next y (by simp)),
        one_mul,ih s e.tail t.tail,faces_cons,map_sub,AddMonoidHom.sub_apply,E.slide_word,
        E.slide_cons π keep w,map_neg]
      abel
    | cons u l rec =>
      obtain ⟨k,r⟩ := u
      by_cases w : π y = i
      · have eq : π y = (i,(k,r)::l).1 := w
        rw [E.via_hit π keep eq,E.inner_prepend,E.fuse_via π keep (t.next y (by simp)),
          one_mul,ih s e.tail t.tail,faces_cons,map_sub,AddMonoidHom.sub_apply,E.slide_word,
          E.slide_cons π keep eq,map_neg]
        abel
      change Strict h (i::vertices (r,l)) at s
      change Align h π (i::vertices (r,l)) (y::ys) at e
      have b := e.none s w
      have step_eq : single (i,(k,r)::l) z = E.prepend i (E.atom k) (single (r,l) z) :=
        (E.prepend_single i k (r,l) z).symm
      rw [step_eq,E.via_skip π keep b,E.slide_miss π keep b]
      exact rec _ _ s.tail (e.drop b)

theorem pick_horiz {h : I → ℕ} {p : Key I K} {ys : List J}
    (s : Strict h (vertices p)) (e : Align h π (vertices p) ys)
    (t : Safe keep ys) (z : M) :
    E.horiz W keep (E.pick W π keep ys (single p z)) = E.pull W π keep (faces ys) (single p z) := by
  cases ys with
  | nil => rw [E.pick_nil,map_zero,faces_nil,map_zero,AddMonoidHom.zero_apply]
  | cons y ys =>
    have ht : Safe keep (y::y::ys) := List.pairwise_cons.mpr
      ⟨by intro j hj;rcases List.mem_cons.mp hj with rfl|a;exact id;exact t.next j a,t⟩
    have b := congrArg (E.first W J) (E.inner_via π keep s e ht 1 z)
    rw [E.first_inner,map_neg,E.first_slide,← E.pick_eq] at b
    exact neg_injective b

end Alphabet
end FiniteOrderTools.Paths
