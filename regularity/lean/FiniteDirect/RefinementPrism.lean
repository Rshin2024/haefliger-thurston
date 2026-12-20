import FiniteDirect.RefinementTuples

/-!
# The two projections from the formal and actual product

For any set map on vertices, we construct its map on normalized chains.
The prism between two maps is a homotopy, including in degree zero.
After a projection identifying the two maps, each prism vanishes by
degeneracy. This yields a contraction of a projection kernel from a
mere set section.
-/

namespace FiniteOrderTools.Refinement.Tuples

variable {X Y Z : Type}

def reindex (f : X → Y) : Raw X →+ Raw Y :=
  FreeAbelianGroup.lift (fun xs => word (xs.map f))

@[simp] lemma reindex_word (f : X → Y) (xs : List X) :
    reindex f (word xs) = word (xs.map f) := FreeAbelianGroup.lift_apply_of _ _

lemma reindex_prepend (f : X → Y) (x : X) (z : Raw X) :
    reindex f (prepend x z) = prepend (f x) (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change reindex f (prepend x (word xs)) = prepend (f x) (reindex f (word xs))
    simp
  | neg _ ih => rw [map_neg, map_neg, ih, map_neg, map_neg]
  | add _ _ ih ik => rw [map_add, map_add, ih, ik, map_add, map_add]

lemma reindex_faces (f : X → Y) (xs : List X) :
    reindex f (faces xs) = faces (xs.map f) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [faces_cons, map_sub, reindex_word, reindex_prepend, ih, List.map_cons, faces_cons]

lemma reindex_boundary (f : X → Y) (z : Raw X) :
    reindex f (boundary X z) = boundary Y (reindex f z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change reindex f (boundary X (word xs)) = boundary Y (reindex f (word xs))
    simp [reindex_faces]
  | neg _ ih => rw [map_neg, map_neg, ih, map_neg, map_neg]
  | add _ _ ih ik => rw [map_add, map_add, ih, ik, map_add, map_add]

lemma Degenerate.map (f : X → Y) {xs : List X} (h : Degenerate xs) :
    Degenerate (xs.map f) := by
  induction h with
  | repeated x xs => exact .repeated (f x) _
  | extend x _ ih => exact .extend (f x) ih

lemma reindex_degenerate (f : X → Y) {z : Raw X} (h : z ∈ degenerateChains X) :
    reindex f z ∈ degenerateChains Y := by
  apply map_of_span _ h
  rintro v ⟨xs,hx,rfl⟩
  rw [reindex_word]
  exact degenerate_word (hx.map f)

lemma reindex_removed (f : X → Y) : removed X ≤ (removed Y).comap (reindex f) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z (rfl | hz)
  · rw [SetLike.mem_coe,AddSubgroup.mem_comap,reindex_word]
    exact removed_nil
  · exact removed_degenerate (reindex_degenerate f hz)

def induced (f : X → Y) : Normal X →+ Normal Y :=
  QuotientAddGroup.map (removed X) (removed Y) (reindex f) (reindex_removed f)

lemma induced_q (f : X → Y) (z : Raw X) : induced f (q X z) = q Y (reindex f z) := rfl

@[simp] lemma induced_simplex (f : X → Y) (xs : List X) :
    induced f (simplex xs) = simplex (xs.map f) := by
  rw [simplex,induced_q,reindex_word]; rfl

lemma induced_chain (f : X → Y) (z : Normal X) : d Y (induced f z) = induced f (d X z) := by
  obtain ⟨t,rfl⟩ := representative z
  rw [induced_q,d_q,d_q,induced_q,reindex_boundary]

def comparison (f : X → Y) : Comparison (complex X) (complex Y) :=
  ⟨induced f,induced_chain f⟩

lemma reindex_comp (g : Y → Z) (f : X → Y) (z : Raw X) :
    reindex g (reindex f z) = reindex (g ∘ f) z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change reindex g (reindex f (word xs)) = reindex _ (word xs)
    simp
  | neg _ ih => rw [map_neg,map_neg,ih,map_neg]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,map_add]

lemma induced_comp (g : Y → Z) (f : X → Y) (z : Normal X) :
    induced g (induced f z) = induced (g ∘ f) z := by
  obtain ⟨t,rfl⟩ := representative z
  rw [induced_q,induced_q,induced_q,reindex_comp]

@[simp] lemma reindex_id (z : Raw X) : reindex id z = z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs => change reindex id (word xs) = word xs; simp
  | neg _ ih => rw [map_neg,ih]
  | add _ _ ih ik => rw [map_add,ih,ik]

@[simp] lemma induced_id (z : Normal X) : induced id z = z := by
  obtain ⟨t,rfl⟩ := representative z
  rw [induced_q,reindex_id]

/-- The j-th summand repeats the j-th input vertex with the two
images f and g. The recursion gives the sign (-1)^j. -/
def prismWords (f g : X → Y) : List X → Raw Y
  | [] => 0
  | x::xs => prepend (f x) (word ((x::xs).map g) - prismWords f g xs)

def prismRaw (f g : X → Y) : Raw X →+ Raw Y := FreeAbelianGroup.lift (prismWords f g)

@[simp] lemma prism_word (f g : X → Y) (xs : List X) :
    prismRaw f g (word xs) = prismWords f g xs := FreeAbelianGroup.lift_apply_of _ _

lemma prism_prepend (f g : X → Y) (x : X) (z : Raw X) :
    prismRaw f g (prepend x z) =
      prepend (f x) (reindex g (prepend x z) - prismRaw f g z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change prismRaw f g (prepend x (word xs)) =
      prepend (f x) (reindex g (prepend x (word xs)) - prismRaw f g (word xs))
    rw [prepend_word,prism_word,reindex_word,prism_word,prismWords]
  | neg _ ih => simp only [map_neg,ih,map_sub]; abel
  | add _ _ ih ik => simp only [map_add,ih,ik,map_sub]; abel

lemma prism_degenerate (f g : X → Y) {xs : List X} (h : Degenerate xs) :
    prismWords f g xs ∈ degenerateChains Y := by
  induction h with
  | repeated x xs =>
    rw [prismWords, prismWords, map_sub]
    exact AddSubgroup.sub_mem _ (prepend_degenerate _ (degenerate_word (.repeated (g x) _)))
      (prepend_twice _ _)
  | extend x h ih =>
    rw [prismWords]
    exact prepend_degenerate _ (AddSubgroup.sub_mem _
      (degenerate_word ((Degenerate.extend x h).map g)) ih)

lemma prism_removed (f g : X → Y) : removed X ≤ (removed Y).comap (prismRaw f g) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z (rfl | hz)
  · rw [SetLike.mem_coe,AddSubgroup.mem_comap,prism_word,prismWords]
    exact AddSubgroup.zero_mem _
  · rw [SetLike.mem_coe,AddSubgroup.mem_comap]
    apply removed_degenerate
    apply map_of_span _ hz
    rintro v ⟨xs,hx,rfl⟩
    rw [prism_word]
    exact prism_degenerate f g hx

lemma prism_homotopy_word (f g : X → Y) (xs : List X) :
    boundary Y (prismWords f g xs) + prismRaw f g (faces xs) =
      word (xs.map g) - word (xs.map f) := by
  induction xs with
  | nil => simp [prismWords]
  | cons x xs ih =>
    have e := eq_sub_of_add_eq ih
    rw [prismWords, boundary_prepend, map_sub, boundary_word, List.map_cons, faces_cons,
      e, faces_cons, map_sub (prismRaw f g), prism_word, prism_prepend, reindex_prepend, reindex_faces]
    simp only [map_sub,List.map_cons,prepend_word]
    abel

lemma prism_homotopy_raw (f g : X → Y) (z : Raw X) :
    boundary Y (prismRaw f g z) + prismRaw f g (boundary X z) = reindex g z - reindex f z := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change boundary Y (prismRaw f g (word xs)) + prismRaw f g (boundary X (word xs)) =
      reindex g (word xs) - reindex f (word xs)
    rw [prism_word,boundary_word,prism_homotopy_word,reindex_word,reindex_word]
  | neg _ ih => simp only [map_neg]; rw [eq_sub_of_add_eq ih]; abel
  | add _ _ ih ik => simp only [map_add]; rw [eq_sub_of_add_eq ih, eq_sub_of_add_eq ik]; abel

def prism (f g : X → Y) : Normal X →+ Normal Y :=
  QuotientAddGroup.map (removed X) (removed Y) (prismRaw f g) (prism_removed f g)

lemma prism_q (f g : X → Y) (z : Raw X) :
    prism f g (q X z) = q Y (prismRaw f g z) := rfl

theorem prism_homotopy (f g : X → Y) (z : Normal X) :
    d Y (prism f g z) + prism f g (d X z) = induced g z - induced f z := by
  obtain ⟨t,rfl⟩ := representative z
  rw [prism_q,d_q,d_q,prism_q,← map_add,prism_homotopy_raw,map_sub,induced_q,induced_q]

lemma prism_projects_degenerate {f g : X → Y} {p : Y → Z} (e : ∀ x, p (f x) = p (g x))
    (xs : List X) : reindex p (prismWords f g xs) ∈ degenerateChains Z := by
  induction xs with
  | nil => simp [prismWords]
  | cons x xs ih =>
    rw [prismWords,reindex_prepend,map_sub,reindex_word,map_sub,prepend_word,e]
    exact AddSubgroup.sub_mem _ (degenerate_word (.repeated _ _)) (prepend_degenerate _ ih)

lemma prism_projects_zero {f g : X → Y} {p : Y → Z} (e : ∀ x, p (f x) = p (g x))
    (z : Normal X) : induced p (prism f g z) = 0 := by
  obtain ⟨t,rfl⟩ := representative z
  rw [prism_q,induced_q]
  apply (QuotientAddGroup.eq_zero_iff _).mpr
  apply removed_degenerate
  induction t using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change reindex p (prismRaw f g (word xs)) ∈ _
    rw [prism_word]
    exact prism_projects_degenerate e xs
  | neg _ ih => rw [map_neg,map_neg]; exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik => rw [map_add,map_add]; exact AddSubgroup.add_mem _ ih ik

/-- A section of sets, with no multiplicativity or additivity condition.
The order of the two maps is chosen for the sign id - s p. -/
theorem projection_kernel (p : X → Y) (s : Y → X) (section_eq : ∀ y, p (s y) = y) :
    Fills (complex X) (induced p).ker (induced p).ker := by
  intro z hz dz
  change d X z = 0 at dz
  change induced p z = 0 at hz
  refine ⟨prism (s ∘ p) id z,prism_projects_zero (fun x => section_eq (p x)) z,?_⟩
  have e := prism_homotopy (s ∘ p) id z
  rw [dz,map_zero,add_zero,induced_id,← induced_comp,hz,map_zero,sub_zero] at e
  exact e

/-- Right translation by constant group elements. -/
def translations (G : Type) [Monoid G] : Translations G (Normal G) where
  op g := induced (fun x => x*g)
  one z := by
    rw [show (fun x : G => x * 1) = id by funext x; exact mul_one x,induced_id]
  mul g h z := by
    rw [induced_comp]
    congr 2
    funext x
    exact (mul_assoc x g h).symm

theorem right (G : Type) [Monoid G] :
    RightLinear (translations G) (translations G) (complex G).d :=
  fun _ z => induced_chain _ z

end FiniteOrderTools.Refinement.Tuples
