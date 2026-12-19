import RefinementPaths

/-!
# Integral normalized homogeneous bar chains
All degrees are collected into one direct sum, as in RefinementTuples.
We first kill the empty tuple and adjacent repetitions, then impose
constant right translation. An arbitrary function acts on the underlying
graded group after last-vertex normalization. Compatibility with the
differential is deduced for group homomorphisms.
-/

namespace HaefligerThurston.Tail

open Refinement Refinement.Tuples

variable {G H I A X Y : Type} [Group G] [Group H] [Group I] [AddCommGroup A]

abbrev Bar (G : Type) [Group G] := (translations G).Coinv

@[simp] lemma last_snoc (xs : List X) (x a : X) : (xs ++ [x]).getLastD a = x := by
  simp [List.getLastD_eq_getLast?,List.getLast?_append]

def normTuple (xs : List G) : List G := xs.map (fun x => x * (xs.getLastD 1)⁻¹)

@[simp] lemma normTuple_nil : normTuple ([] : List G) = [] := rfl

@[simp] lemma normTuple_length (xs : List G) : (normTuple xs).length = xs.length :=
  List.length_map _

@[simp] lemma normTuple_last (xs : List G) : (normTuple xs).getLastD 1 = 1 := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x _ => simp [normTuple]

lemma normTuple_eq {xs : List G} (h : xs.getLastD 1 = 1) : normTuple xs = xs := by
  rw [normTuple,h]
  simp

@[simp] lemma normTuple_translate (xs : List G) (g : G) :
    normTuple (xs.map (fun x => x * g)) = normTuple xs := by
  induction xs using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs x _ =>
    simp only [normTuple,List.map_append,List.map_cons,List.map_nil,last_snoc,List.map_map]
    simp [Function.comp_def,mul_assoc]

lemma last_map_one {f : G → H} (hf : f 1 = 1) (xs : List G) :
    (xs.map f).getLastD 1 = f (xs.getLastD 1) := by
  simpa only [hf] using (List.getLastD_map (f := f) (l := xs) (a := 1))

namespace Bar

def proj (G : Type) [Group G] : Normal G →+ Bar G := (translations G).q

def raw (G : Type) [Group G] : Raw G →+ Bar G := (proj G).comp (q G)

def gen (xs : List G) : Bar G := proj G (simplex xs)

lemma raw_word (xs : List G) : raw G (word xs) = gen xs := rfl

@[simp] lemma gen_nil : gen ([] : List G) = 0 := by rw [gen,simplex_nil,map_zero]

lemma gen_degenerate {xs : List G} (h : Degenerate xs) : gen xs = 0 := by
  rw [gen,simplex_degenerate h,map_zero]

lemma proj_surj (G : Type) [Group G] : Function.Surjective (proj G) :=
  QuotientAddGroup.mk'_surjective _

lemma raw_surj (G : Type) [Group G] : Function.Surjective (raw G) :=
  (proj_surj G).comp representative

lemma proj_invariant (g : G) (z : Normal G) :
    proj G ((translations G).op g z) = proj G z := by
  rw [← sub_eq_zero,← map_sub]
  exact ((translations G).q_zero _).mpr (AddSubgroup.subset_closure ⟨g,z,rfl⟩)

@[simp] lemma gen_translate (xs : List G) (g : G) :
    gen (xs.map (fun x => x * g)) = gen xs := by
  rw [gen,← induced_simplex]
  exact proj_invariant g _

@[simp] lemma gen_normalize (xs : List G) : gen (normTuple xs) = gen xs :=
  gen_translate _ _

theorem ext_gen {f g : Bar G →+ A} (h : ∀ xs : List G, f (gen xs) = g (gen xs)) :
    f = g := by
  apply AddMonoidHom.ext
  intro z
  obtain ⟨w,rfl⟩ := raw_surj G z
  induction w using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs => exact h xs
  | neg _ ih => rw [map_neg,map_neg,map_neg,ih]
  | add _ _ ih ik => rw [map_add,map_add,map_add,ih,ik]

theorem ext_last {f g : Bar G →+ A} (h : ∀ xs : List G, f (gen (xs ++ [1])) =
    g (gen (xs ++ [1]))) : f = g := by
  apply ext_gen
  intro xs
  rw [← gen_normalize xs]
  induction xs using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x _ =>
    simp only [normTuple,last_snoc,List.map_append,List.map_cons,List.map_nil,mul_inv_cancel]
    exact h _

def descend (f : Normal G →+ A) (hf : ∀ g z, f ((translations G).op g z) = f z) :
    Bar G →+ A :=
  QuotientAddGroup.lift (translations G).relations f (by
    apply (AddSubgroup.closure_le _).mpr
    rintro z ⟨g,w,rfl⟩
    rw [SetLike.mem_coe,AddMonoidHom.mem_ker,map_sub,hf,sub_self])

lemma descend_proj (f : Normal G →+ A) (hf) (z : Normal G) :
    descend f hf (proj G z) = f z := rfl

def liftNormal (f : List G → A) (hn : f [] = 0) (hd : ∀ xs, Degenerate xs → f xs = 0) :
    Normal G →+ A :=
  QuotientAddGroup.lift (removed G) (FreeAbelianGroup.lift f) (by
    apply (AddSubgroup.closure_le _).mpr
    rintro z (rfl|hz)
    · rw [SetLike.mem_coe,AddMonoidHom.mem_ker,word,FreeAbelianGroup.lift_apply_of,hn]
    · apply (AddSubgroup.closure_le _).mpr _ hz
      rintro w ⟨xs,h,rfl⟩
      rw [SetLike.mem_coe,AddMonoidHom.mem_ker,word,FreeAbelianGroup.lift_apply_of,hd xs h])

omit [Group G] in
lemma liftNormal_simplex (f : List G → A) (hn hd) (xs : List G) :
    liftNormal f hn hd (simplex xs) = f xs := FreeAbelianGroup.lift_apply_of _ _

def lift (f : List G → A) (hn : f [] = 0) (hd : ∀ xs, Degenerate xs → f xs = 0)
    (ht : ∀ xs g, f (xs.map (fun x => x * g)) = f xs) : Bar G →+ A :=
  descend (liftNormal f hn hd) (by
    intro g z
    obtain ⟨w,rfl⟩ := representative z
    induction w using FreeAbelianGroup.induction_on with
    | zero => simp
    | of xs =>
      change liftNormal f hn hd (induced (fun x => x * g) (simplex xs)) =
        liftNormal f hn hd (simplex xs)
      rw [induced_simplex,liftNormal_simplex,liftNormal_simplex,ht]
    | neg _ ih => rw [map_neg,map_neg,map_neg,map_neg,ih]
    | add _ _ ih ik => rw [map_add,map_add,map_add,map_add,ih,ik])

lemma lift_gen (f : List G → A) (hn hd ht) (xs : List G) : lift f hn hd ht (gen xs) = f xs :=
  liftNormal_simplex f hn hd xs

/-- The alternating homogeneous bar boundary. -/
def diff (G : Type) [Group G] : Bar G →+ Bar G := (right G).induced

lemma diff_proj (z : Normal G) : diff G (proj G z) = proj G (d G z) := rfl

lemma diff_gen (xs : List G) : diff G (gen xs) = raw G (faces xs) := by
  rw [gen,diff_proj,simplex,d_q,boundary_word]
  rfl

@[simp] lemma diff_sq (z : Bar G) : diff G (diff G z) = 0 := by
  obtain ⟨w,rfl⟩ := proj_surj G z
  rw [diff_proj,diff_proj,d_sq,map_zero]

def chain (G : Type) [Group G] : Differential (Bar G) := ⟨diff G,diff_sq⟩

/-- Only a homomorphism of graded abelian groups in general. -/
def relabel (f : G → H) : Bar G →+ Bar H :=
  lift (fun xs => gen ((normTuple xs).map f)) gen_nil
    (fun _ h => gen_degenerate ((h.map _).map f)) (fun _ _ => by rw [normTuple_translate])

lemma relabel_gen (f : G → H) (xs : List G) :
    relabel f (gen xs) = gen ((normTuple xs).map f) := lift_gen _ _ _ _ xs

lemma relabel_fixed (f : G → H) {xs : List G} (hx : xs.getLastD 1 = 1) :
    relabel f (gen xs) = gen (xs.map f) := by rw [relabel_gen,normTuple_eq hx]

lemma relabel_comp (g : H → I) {f : G → H} (hf : f 1 = 1) (z : Bar G) :
    relabel g (relabel f z) = relabel (g ∘ f) z := by
  suffices e : (relabel g).comp (relabel f) = relabel (g ∘ f) from DFunLike.congr_fun e z
  apply ext_gen
  intro xs
  have eq : ((normTuple xs).map f).getLastD 1 = 1 := by
    rw [last_map_one hf,normTuple_last,hf]
  rw [AddMonoidHom.comp_apply,relabel_gen,relabel_fixed g eq,List.map_map,relabel_gen]

@[simp] lemma relabel_id (z : Bar G) : relabel id z = z := by
  have e : relabel (id : G → G) = AddMonoidHom.id (Bar G) := by
    apply ext_gen
    intro xs
    rw [relabel_gen,List.map_id,gen_normalize]
    rfl
  rw [e]
  rfl

def push (f : G →* H) : Bar G →+ Bar H := relabel f

@[simp] lemma push_gen (f : G →* H) (xs : List G) : push f (gen xs) = gen (xs.map f) := by
  rw [push,relabel_gen,normTuple,List.map_map]
  simpa only [List.map_map,Function.comp_def,map_mul] using
    gen_translate (xs.map f) (f ((xs.getLastD 1)⁻¹))

lemma push_proj (f : G →* H) (z : Normal G) : push f (proj G z) = proj H (induced f z) := by
  obtain ⟨w,rfl⟩ := representative z
  induction w using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change push f (gen xs) = proj H (induced f (simplex xs))
    rw [push_gen,induced_simplex]
    rfl
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]

lemma push_raw (f : G →* H) (z : Raw G) : push f (raw G z) = raw H (reindex f z) := by
  rw [raw,AddMonoidHom.comp_apply,push_proj,induced_q]
  rfl

lemma push_diff (f : G →* H) (z : Bar G) : push f (diff G z) = diff H (push f z) := by
  obtain ⟨w,rfl⟩ := proj_surj G z
  rw [diff_proj,push_proj,push_proj,diff_proj,induced_chain]

lemma push_comp (g : H →* I) (f : G →* H) (z : Bar G) :
    push g (push f z) = push (g.comp f) z := relabel_comp g (map_one f) z

end Bar

end HaefligerThurston.Tail
