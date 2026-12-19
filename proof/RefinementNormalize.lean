import RefinementPaths

/-!
# Free generators over the constant group ring

A tuple is normalized on the right using the last vertex. We prove the
universal extension property for the actual normalized chains of E G,
including auxiliary empty and degenerate tuples.
-/

namespace HaefligerThurston.Refinement.Tuples

variable {X G B : Type} [Group G] [AddCommGroup B]

def last (xs : List G) := xs.getLastD 1

def normalize (xs : List G) := xs.map (fun g => g * (last xs)⁻¹)

lemma last_map (f : X → G) (x : X) (xs : List X) :
    last ((x::xs).map f) = f (xs.getLastD x) := by
  rw [last,List.map_cons,List.getLastD_cons,List.getLastD_map]

lemma normalized_last (xs : List G) : last (normalize xs) = 1 := by
  cases xs with
  | nil => rfl
  | cons x xs => rw [normalize,last_map,last,List.getLastD_cons,mul_inv_cancel]

lemma normalize_fixed {xs : List G} (h : last xs = 1) : normalize xs = xs := by
  simp [normalize,h]

lemma last_mul (g x : G) (xs : List G) :
    last ((x::xs).map (fun t => t*g)) = last (x::xs) * g := by
  rw [last_map,last,List.getLastD_cons]

lemma normalize_mul (g : G) (xs : List G) : normalize (xs.map (fun t => t*g)) = normalize xs := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [normalize,normalize,last_mul,List.map_map]
    apply List.map_inj_left.mpr
    intro t _
    simp [mul_inv_rev,← mul_assoc]

lemma restore (xs : List G) :
    (translations G).op (last xs) (simplex (normalize xs)) = simplex xs := by
  change induced (fun t => t * last xs) (simplex (normalize xs)) = _
  rw [induced_simplex,normalize,List.map_map]
  simp [Function.comp_def]

abbrev Index (G : Type) [Group G] := {xs : List G // last xs = 1}

def index (xs : List G) : Index G := ⟨normalize xs,normalized_last xs⟩

def generator (i : Index G) := simplex i.val

lemma index_fixed (i : Index G) : index i.val = i := Subtype.ext (normalize_fixed i.property)

lemma index_mul (g : G) (xs : List G) : index (xs.map (fun t => t*g)) = index xs :=
  Subtype.ext (normalize_mul g xs)

def expand (β : Translations G B) (f : Index G → B) : Raw G →+ B :=
  FreeAbelianGroup.lift (fun xs => β.op (last xs) (f (index xs)))

lemma expand_word (β : Translations G B) (f : Index G → B) (xs : List G) :
    expand β f (word xs) = β.op (last xs) (f (index xs)) :=
  FreeAbelianGroup.lift_apply_of _ _

lemma expand_nil (β : Translations G B) {f : Index G → B}
    (hf : ∀ i, generator i = 0 → f i = 0) : expand β f (word []) = 0 := by
  rw [expand_word,hf (index []) simplex_nil,map_zero]

lemma expand_removed (β : Translations G B) {f : Index G → B}
    (hf : ∀ i, generator i = 0 → f i = 0) : removed G ≤ (expand β f).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z (rfl|h)
  · exact expand_nil β hf
  · apply (AddSubgroup.closure_le _).mpr _ h
    rintro v ⟨xs,hx,rfl⟩
    have hz : generator (index xs) = 0 :=
      simplex_degenerate (hx.map (fun g => g * (last xs)⁻¹))
    rw [SetLike.mem_coe,AddMonoidHom.mem_ker,expand_word,hf _ hz,map_zero]

lemma expand_right (β : Translations G B) {f : Index G → B}
    (hf : ∀ i, generator i = 0 → f i = 0) (g : G) (z : Raw G) :
    expand β f (reindex (fun t => t*g) z) = β.op g (expand β f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change expand β f (reindex (fun t => t*g) (word xs)) = β.op g (expand β f (word xs))
    rw [reindex_word]
    cases xs with
    | nil => rw [List.map_nil, expand_nil β hf, map_zero]
    | cons x xs => rw [expand_word, expand_word, index_mul,last_mul,β.mul]
  | neg _ ih => rw [map_neg,map_neg,ih,map_neg,map_neg]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,map_add,map_add]

theorem normalized_free (G : Type) [Group G] : FreeAt (translations G) generator := by
  intro B _ β f hf
  let F := QuotientAddGroup.lift (removed G) (expand β f) (expand_removed β hf)
  refine ⟨F,?_,?_⟩
  · intro g z
    obtain ⟨t,rfl⟩ := representative z
    exact expand_right β hf g t
  · intro i
    change expand β f (word i.val) = f i
    rw [expand_word,index_fixed,i.property,β.one]

/-- The designated normalization is unique up to a discarded zero input.
A translated term at a fixed generator can always be restored using its
original last vertex. -/
lemma restore_in_slot {A : Type} [AddCommGroup A] {α : Translations G A}
    {ι : Normal G →+ A} (hι : RightLinear (translations G) α ι) (xs : List G) :
    ι (simplex xs) = α.op (last xs) (ι (simplex (normalize xs))) := by
  rw [← hι,restore]

end HaefligerThurston.Refinement.Tuples
