import TransportCore.PathsCubeMap

/-!
# Nonaugmented ordered tuples

We retain repeated vertices. Only the coefficient of the empty
tuple is removed from the differential. A cone to a fresh symbol
contracts the residual tuple to its degree-zero augmentation.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Finsupp Refinement Refinement.Tuples

variable {X Y : Type}

def aug (X : Type) := (emptyWeight X).comp (boundary X)
def vac (X : Type) : ℤ →+ Raw X where
  toFun a := a • word []
  map_zero' := zero_smul _ _
  map_add' _ _ := add_smul _ _ _
def ordinary (X : Type) := boundary X - (vac X).comp (aug X)

lemma aug_val (z : Raw X) : aug X z = emptyWeight X (boundary X z) := rfl
lemma aug_q (z : Raw X) : aug X z = eps X (q X z) := rfl
lemma vac_val (n : ℤ) : vac X n = n • word [] := rfl
lemma ordinary_val (z : Raw X) :
    ordinary X z = boundary X z - aug X z • word [] := rfl

@[simp] lemma aug_empty : aug X (word []) = 0 := by rw [aug_val,boundary_word,faces_nil,map_zero]
@[simp] lemma aug_point (x : X) : aug X (word [x]) = 1 := eps_point x
@[simp] lemma aug_higher (x y : X) (xs : List X) : aug X (word (x::y::xs)) = 0 := eps_higher _ _ _
@[simp] lemma aug_ordinary (z : Raw X) : aug X (ordinary X z) = 0 := by
  rw [ordinary_val,map_sub,map_zsmul,aug_empty,aug_val,boundary_sq,map_zero,smul_zero,sub_zero]

@[simp] lemma ordinary_empty : ordinary X (word []) = 0 := by simp [ordinary_val]
@[simp] lemma ordinary_point (x : X) : ordinary X (word [x]) = 0 := by
  simp [ordinary_val,faces_cons]
@[simp] lemma ordinary_higher (x y : X) (xs : List X) :
    ordinary X (word (x::y::xs)) = faces (x::y::xs) := by simp [ordinary_val]
@[simp] lemma ordinary_sq (z : Raw X) : ordinary X (ordinary X z) = 0 := by
  rw [ordinary_val,aug_ordinary,ordinary_val,map_sub,boundary_sq,map_zsmul,boundary_word,
    faces_nil,smul_zero,zero_smul,sub_zero,sub_zero]

lemma empty_reindex (f : X → Y) (z : Raw X) :
    emptyWeight Y (reindex f z) = emptyWeight X z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ e => simp only [map_neg,e]
  | add _ _ e g => simp only [map_add,e,g]
  | of xs => change emptyWeight Y (reindex f (word xs)) = emptyWeight X (word xs); cases xs <;> simp

lemma aug_reindex (f : X → Y) (z : Raw X) : aug Y (reindex f z) = aug X z := by
  rw [aug_val,← reindex_boundary,empty_reindex];rfl

lemma ordinary_reindex (f : X → Y) (z : Raw X) :
    ordinary Y (reindex f z) = reindex f (ordinary X z) := by
  rw [ordinary_val,ordinary_val,aug_reindex,← reindex_boundary,map_sub,map_zsmul,reindex_word]
  rfl

lemma empty_prism (f g : X → Y) (z : Raw X) : emptyWeight Y (prismRaw f g z) = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ e => simp only [map_neg,e,neg_zero]
  | add _ _ e g => simp only [map_add,e,g,zero_add]
  | of xs =>
    change emptyWeight Y (prismRaw f g (word xs)) = 0
    cases xs <;> simp [prismWords]

lemma aug_prism (f g : X → Y) (z : Raw X) : aug Y (prismRaw f g z) = 0 := by
  rw [aug_val,eq_sub_of_add_eq (prism_homotopy_raw f g z),map_sub,map_sub,
    empty_reindex,empty_reindex,empty_prism,sub_self,sub_zero]

lemma ordinary_prism (f g : X → Y) (z : Raw X) :
    ordinary Y (prismRaw f g z) + prismRaw f g (ordinary X z) = reindex g z - reindex f z := by
  rw [ordinary_val,ordinary_val,aug_prism,zero_smul,sub_zero,map_sub,map_zsmul,prism_word,
    prismWords,smul_zero,sub_zero,prism_homotopy_raw]

def eraseEmpty (X : Type) := AddMonoidHom.id (Raw X) - (vac X).comp (emptyWeight X)

lemma eraseEmpty_apply (z : Raw X) : eraseEmpty X z = z - emptyWeight X z • word [] := rfl

@[simp] lemma eraseEmpty_nil : eraseEmpty X (word []) = 0 := by simp [eraseEmpty_apply]
@[simp] lemma eraseEmpty_cons (x : X) (xs : List X) : eraseEmpty X (word (x::xs)) = word (x::xs) :=
  by simp [eraseEmpty_apply]

lemma density (x : X) (z : Raw X) : aug X (prepend x z) = emptyWeight X z := by
  rw [aug_val,boundary_prepend,map_sub,empty_prepend,sub_zero]

lemma density_vertex (x : X) (m : ℤ) : aug X (vertex x m) = m := by
  change aug X (m • word [x]) = m
  rw [map_zsmul,aug_point,zsmul_eq_mul,mul_one,Int.cast_id]

lemma cone_aug (x : X) (z : Raw X) : aug X (coneRaw x z) = 0 := by
  rw [coneRaw_apply,map_sub,density,density_vertex,sub_self]

lemma contract (x : X) (z : Raw X) :
    ordinary X (coneRaw x z) + coneRaw x (ordinary X z) =
      eraseEmpty X z - vertex x (aug X z) := by
  rw [ordinary_val,cone_aug,zero_smul,sub_zero,ordinary_val,map_sub,map_zsmul,coneRaw_nil,
    smul_zero,sub_zero,coneRaw_apply,coneRaw_apply,map_sub,boundary_prepend,eraseEmpty_apply,
    aug_val]
  have e (m : ℤ) : boundary X (vertex x m) = m • word [] := by
    change boundary X (m • word [x]) = _
    rw [map_zsmul,boundary_word,faces_cons,faces_nil,map_zero,sub_zero]
  rw [e];abel

def gather (x : Y) (f : X → Y) := (coneRaw x).comp (reindex f)

lemma gather_homotopy (x : Y) (f : X → Y) (z : Raw X) :
    ordinary Y (gather x f z) + gather x f (ordinary X z) =
      (reindex f).comp (eraseEmpty X) z - (vertex x).comp (aug X) z := by
  simp only [gather,AddMonoidHom.comp_apply,← ordinary_reindex,contract,aug_reindex]
  rw [eraseEmpty_apply,eraseEmpty_apply,empty_reindex,map_sub,map_zsmul,reindex_word];rfl

end FiniteOrderTools.Paths.Cube
