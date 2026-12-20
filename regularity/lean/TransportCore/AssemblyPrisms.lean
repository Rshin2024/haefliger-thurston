import FiniteDirect.RefinementPaths

/-!
# Ordered prisms with repeated vertices

The maps in a plan send the original list of decorated vertices
through successive simultaneous changes. We subtract the usual
old-prefix/new-suffix prism so its boundary reads old minus new.
A final cone is valid on the augmented tuple complex. No normalization
is made in this direction.
-/

namespace FiniteOrderTools.Assembly.Prism
noncomputable section

open Refinement Refinement.Tuples

variable {Y Z : Type}

inductive Cross (f g : Y → Y) : List Y → List Y → Prop
  | now (x : Y) (xs : List Y) : Cross f g (x::xs) (f x::(x::xs).map g)
  | later (x : Y) {xs ys} (h : Cross f g xs ys) : Cross f g (x::xs) (f x::ys)

lemma Cross.length {f g : Y → Y} {xs ys : List Y} (h : Cross f g xs ys) :
    ys.length = xs.length + 1 := by
  induction h with
  | now => simp
  | later _ _ ih => simp [ih]

lemma included {P Q : List Y → Prop} (h : ∀ xs, P xs → Q xs) : words P ≤ words Q := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z ⟨w,hw,rfl⟩
  exact word_mem (h _ hw)

lemma prism_words (f g : Y → Y) (xs : List Y) :
    prismRaw f g (word xs) ∈ words (Cross f g xs) := by
  rw [prism_word]
  induction xs with
  | nil => rw [prismWords]; exact AddSubgroup.zero_mem _
  | cons x xs ih =>
    rw [prismWords,map_sub,prepend_word]
    exact AddSubgroup.sub_mem _ (word_mem (.now _ _))
      (prepend_words (fun _ h => Cross.later x h) ih)

inductive Trail : (Y → Y) → List (Y → Y) → Y → List Y → List Y → Prop
  | last (f : Y → Y) (c : Y) (xs : List Y) : Trail f [] c xs (c::xs.map f)
  | this {f g : Y → Y} (gs : List (Y → Y)) (c : Y) {xs ys} (h : Cross f g xs ys) :
      Trail f (g::gs) c xs ys
  | next (f : Y → Y) {g : Y → Y} {gs c xs ys} (h : Trail g gs c xs ys) :
      Trail f (g::gs) c xs ys

lemma Trail.length {f : Y → Y} {gs c xs ys} (h : Trail f gs c xs ys) :
    ys.length = xs.length + 1 := by
  induction h with
  | last => simp
  | this _ _ a => exact a.length
  | next _ _ ih => exact ih

def cone (c : Y) (f : Y → Y) : List (Y → Y) → Raw Y →+ Raw Y
  | [] => (prepend c).comp (reindex f)
  | g::gs => cone c g gs - prismRaw f g

lemma cone_word (c : Y) (f : Y → Y) (gs : List (Y → Y)) (xs : List Y) :
    cone c f gs (word xs) ∈ words (Trail f gs c xs) := by
  induction gs generalizing f with
  | nil =>
    rw [cone,AddMonoidHom.comp_apply,reindex_word,prepend_word]
    exact word_mem (.last _ _ _)
  | cons g gs ih =>
    rw [cone,AddMonoidHom.sub_apply]
    exact AddSubgroup.sub_mem _ (included (fun _ h => Trail.next f h) (ih g))
      (included (fun _ h => Trail.this gs c h) (prism_words f g xs))

lemma cone_nil (c : Y) (f : Y → Y) (gs : List (Y → Y)) :
    cone c f gs (word []) = word [c] := by
  induction gs generalizing f with
  | nil => rw [cone,AddMonoidHom.comp_apply,reindex_word,List.map_nil,prepend_word]
  | cons g _ ih => rw [cone,AddMonoidHom.sub_apply,ih,prism_word,prismWords,sub_zero]

theorem cone_cycle (c : Y) (gs : List (Y → Y)) (f : Y → Y) {z : Raw Y}
    (hz : boundary _ z = 0) :
    boundary _ (cone c f gs z) = reindex f z := by
  induction gs generalizing f with
  | nil => rw [cone,AddMonoidHom.comp_apply,boundary_prepend,← reindex_boundary,hz,
      map_zero,map_zero,sub_zero]
  | cons g gs ih =>
    have e := prism_homotopy_raw f g z
    rw [hz,map_zero,add_zero] at e
    rw [cone,AddMonoidHom.sub_apply,map_sub,ih,e,sub_sub_cancel]

def Respects (p : Y → Z) (f : Y → Y) (g : Z → Z) := ∀ y, p (f y) = g (p y)

lemma reindex_compatible {p : Y → Z} {f : Y → Y} {F : Z → Z}
    (hf : Respects p f F) (z : Raw Y) : reindex p (reindex f z) = reindex F (reindex p z) := by
  rw [reindex_comp,reindex_comp,show p ∘ f = F ∘ p from funext hf]

lemma prism_compatible {p : Y → Z} {f g : Y → Y} {F G : Z → Z}
    (hf : Respects p f F) (hg : Respects p g G) (z : Raw Y) :
    reindex p (prismRaw f g z) = prismRaw F G (reindex p z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ix iy => simp only [map_add,ix,iy]
  | of xs =>
    change reindex p (prismRaw f g (word xs)) = prismRaw F G (reindex p (word xs))
    induction xs with
    | nil => simp [prismWords]
    | cons x xs ih =>
      rw [prism_word,prismWords,reindex_prepend,map_sub,hf,
        ← reindex_word g,reindex_compatible hg,← prism_word,ih,reindex_word,
        reindex_word,List.map_cons,prism_word,prismWords,reindex_word,prism_word]

theorem cone_compatible (p : Y → Z) {f : Y → Y} {F : Z → Z} {gs Gs}
    (hf : Respects p f F) (hs : List.Forall₂ (Respects p) gs Gs) (c : Y) (z : Raw Y) :
    reindex p (cone c f gs z) = cone (p c) F Gs (reindex p z) := by
  induction hs generalizing f F with
  | nil =>
    rw [cone,cone,AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,
      reindex_prepend,reindex_compatible hf]
  | cons h _ ih =>
    rw [cone,cone,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,map_sub,ih h,
      prism_compatible hf h]

end
end FiniteOrderTools.Assembly.Prism
