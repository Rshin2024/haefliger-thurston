import TailCoordinates
import TailBar

/-!
# Two differentials on the same normalized graded group

The product differential and the differential transported from E
differ solely in the last face. This is proved on the actual quotient
chains, including the sign of that face. Both constructions commute
with the projection to the base and all compatible sheet maps.
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples Bar

variable {X Y E K Q E' Q' : Type} [Group E] [Group K] [Group Q] [Group E'] [Group Q']

/-- Append a fixed vertex to every tuple in an unnormalized chain. -/
def snoc (x : X) : Raw X →+ Raw X :=
  FreeAbelianGroup.lift (fun xs => word (xs ++ [x]))

@[simp] lemma snoc_word (x : X) (xs : List X) :
    snoc x (word xs) = word (xs ++ [x]) := FreeAbelianGroup.lift_apply_of _ _

lemma snoc_prepend (x y : X) (z : Raw X) :
    snoc y (prepend x z) = prepend x (snoc y z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change snoc y (prepend x (word xs)) = prepend x (snoc y (word xs))
    rw [prepend_word,snoc_word,snoc_word,prepend_word]
    rfl
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

lemma faces_snoc (xs : List X) (x : X) :
    faces (xs ++ [x]) = snoc x (faces xs) + sign _ xs.length (word xs) := by
  induction xs with
  | nil => simp [faces_cons]
  | cons y xs ih =>
    rw [List.cons_append,faces_cons,ih,faces_cons,map_sub,snoc_word,snoc_prepend,map_add,
      sign_natural,prepend_word,List.length_cons,sign_succ]
    abel

lemma reindex_snoc (f : X → Y) (x : X) (z : Raw X) :
    reindex f (snoc x z) = snoc (f x) (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change reindex f (snoc x (word xs)) = snoc (f x) (reindex f (word xs))
    simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

namespace Chart

noncomputable section

variable (C : Chart E K Q)

def encode : Bar E →+ Bar (K × Q) := relabel C.coords

def decode : Bar (K × Q) →+ Bar E := relabel C.glue

@[simp] theorem encode_decode (z : Bar (K × Q)) : C.encode (C.decode z) = z := by
  rw [encode,decode,relabel_comp _ C.glue_one]
  have e : C.coords ∘ C.glue = id := funext C.coords_glue
  rw [e,relabel_id]

@[simp] theorem decode_encode (z : Bar E) : C.decode (C.encode z) = z := by
  rw [decode,encode,relabel_comp _ C.coords_one]
  have e : C.glue ∘ C.coords = id := funext C.glue_coords
  rw [e,relabel_id]

def asGraded : Bar E ≃+ Bar (K × Q) where
  toFun := C.encode
  invFun := C.decode
  left_inv := C.decode_encode
  right_inv := C.encode_decode
  map_add' := map_add _

def twisted : Bar (K × Q) →+ Bar (K × Q) := C.encode.comp ((diff E).comp C.decode)

lemma twisted_apply (z : Bar (K × Q)) :
    C.twisted z = C.encode (diff E (C.decode z)) := rfl

theorem encode_diff (z : Bar E) : C.encode (diff E z) = C.twisted (C.encode z) := by
  rw [twisted_apply,decode_encode]

theorem decode_twisted (z : Bar (K × Q)) :
    C.decode (C.twisted z) = diff E (C.decode z) := by
  rw [twisted_apply,decode_encode]

@[simp] theorem twisted_sq (z : Bar (K × Q)) : C.twisted (C.twisted z) = 0 := by
  rw [twisted_apply,decode_twisted,diff_sq,map_zero]

def delta : Bar (K × Q) →+ Bar (K × Q) := C.twisted - diff _

def base (K Q : Type) [Group K] [Group Q] : Bar (K × Q) →+ Bar Q :=
  push (MonoidHom.snd K Q)

lemma base_encode (z : Bar E) : base K Q (C.encode z) = push C.p z := by
  rw [base,push,encode,relabel_comp _ C.coords_one]
  have e : (MonoidHom.snd K Q : K × Q → Q) ∘ C.coords = C.p := funext C.snd_coords
  rw [e]
  rfl

lemma base_twisted (z : Bar (K × Q)) : base K Q (C.twisted z) = diff Q (base K Q z) := by
  rw [twisted_apply,base_encode,push_diff,← base_encode,encode_decode]

@[simp] theorem base_delta (z : Bar (K × Q)) : base K Q (C.delta z) = 0 := by
  rw [delta,AddMonoidHom.sub_apply,map_sub,base_twisted,base,push_diff,sub_self]

namespace Square

variable {C : Chart E K Q} {D : Chart E' K Q'} (F : Square C D)

lemma push_encode (z : Bar E) : push F.prodMap (C.encode z) = D.encode (push F.top z) := by
  rw [push,encode,relabel_comp _ C.coords_one,encode,push,relabel_comp _ (map_one F.top)]
  exact congrArg (fun f : E → K × Q' => relabel f z) (funext F.on_coords)

lemma push_decode (z : Bar (K × Q)) : push F.top (C.decode z) = D.decode (push F.prodMap z) := by
  rw [← encode_decode C z] -- normalization is the only point where choices enter
  rw [decode_encode,F.push_encode,decode_encode]

theorem push_twisted (z : Bar (K × Q)) :
    push F.prodMap (C.twisted z) = D.twisted (push F.prodMap z) := by
  rw [twisted_apply,twisted_apply,F.push_encode,push_diff,F.push_decode]

theorem push_delta (z : Bar (K × Q)) :
    push F.prodMap (C.delta z) = D.delta (push F.prodMap z) := by
  rw [delta,delta,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,map_sub,F.push_twisted,push_diff]

end Square

lemma decode_fixed {xs : List (K × Q)} (h : xs.getLastD 1 = 1) :
    C.decode (gen xs) = gen (xs.map C.glue) := relabel_fixed _ h

/-- All nonlast faces still end at the unit. -/
lemma encode_snoc (z : Raw (K × Q)) :
    C.encode (raw E (snoc 1 (reindex C.glue z))) = raw _ (snoc 1 z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change C.encode (raw E (snoc 1 (reindex C.glue (word xs)))) = raw _ (snoc 1 (word xs))
    rw [reindex_word,snoc_word,raw_word,snoc_word,raw_word,encode,
      relabel_fixed _ (last_snoc _ 1 1)]
    have e : C.coords ∘ C.glue = id := funext C.coords_glue
    rw [List.map_append,List.map_map,e,List.map_id,List.map_cons,coords_one,List.map_nil]
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

/-- On the omitted-last-vertex face we must normalize in E before applying
the section coordinates. -/
lemma encode_last (xs : List (K × Q)) :
    C.encode (gen (xs.map C.glue)) = gen (xs.map (C.twistedAt (xs.getLastD 1))) := by
  rw [encode,relabel_gen,normTuple,last_map_one C.glue_one,List.map_map,List.map_map]
  rfl

/-- The difference of the two signed boundaries on every normalized
generator, including the singleton and degenerate generators. -/
theorem delta_last (xs : List (K × Q)) :
    C.delta (gen (xs ++ [1])) =
      sign _ xs.length (gen (xs.map (C.twistedAt (xs.getLastD 1))) - gen xs) := by
  rw [delta,AddMonoidHom.sub_apply,twisted_apply,decode_fixed _ (last_snoc _ 1 1),
    List.map_append,List.map_cons,List.map_nil,glue_one,diff_gen,diff_gen,faces_snoc,
    faces_snoc,List.length_map,← reindex_faces,map_add,map_add,map_add,encode_snoc,
    sign_natural,sign_natural,sign_natural,raw_word,raw_word,encode_last,map_sub]
  abel

theorem delta_unchanged {xs : List (K × Q)} (h : (xs.getLastD 1).2 = 1) :
    C.delta (gen (xs ++ [1])) = 0 := by
  rw [delta_last,show C.twistedAt (xs.getLastD 1) = (fun x => x * (xs.getLastD 1)⁻¹)
    from funext (C.twisted_fiber h),gen_translate,sub_self,map_zero]

end
end Chart

end HaefligerThurston.Tail
