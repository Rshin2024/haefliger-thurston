import FiniteDirect.RefinementAction

/-!
# Normalized tuple chains and the local coefficient contraction

A list represents a simplex of E X, with the empty list in degree -1
in the auxiliary complex. We quotient by the empty list and all adjacent
repetitions to obtain ordinary normalized chains. The contraction prepends
one fixed vertex on the entire component. Its correction on the empty
list matters in the nonaugmented quotient.
-/

namespace FiniteOrderTools.Refinement.Tuples

variable {X Y : Type}

abbrev Raw (X : Type) := FreeAbelianGroup (List X)
abbrev word (xs : List X) : Raw X := FreeAbelianGroup.of xs

def prepend (x : X) : Raw X →+ Raw X :=
  FreeAbelianGroup.lift (fun xs => word (x :: xs))

@[simp] lemma prepend_word (x : X) (xs : List X) : prepend x (word xs) = word (x :: xs) :=
  FreeAbelianGroup.lift_apply_of _ _

def faces : List X → Raw X
  | [] => 0
  | x :: xs => word xs - prepend x (faces xs)

def boundary (X : Type) : Raw X →+ Raw X := FreeAbelianGroup.lift faces

@[simp] lemma boundary_word (xs : List X) : boundary X (word xs) = faces xs :=
  FreeAbelianGroup.lift_apply_of _ _

lemma faces_cons (x : X) (xs : List X) :
    faces (x::xs) = word xs - prepend x (faces xs) := rfl

@[simp] lemma faces_nil : faces ([] : List X) = 0 := rfl

lemma boundary_prepend (x : X) (z : Raw X) :
    boundary X (prepend x z) = z - prepend x (boundary X z) := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs => exact by rw [show FreeAbelianGroup.of xs = word xs from rfl,
      prepend_word, boundary_word, boundary_word, faces_cons]
  | neg _ ih => simp only [map_neg, ih]; abel
  | add _ _ ih ik => simp only [map_add, ih, ik]; abel

@[simp] lemma boundary_faces (xs : List X) : boundary X (faces xs) = 0 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [faces_cons, map_sub, boundary_word, boundary_prepend, ih, map_zero, sub_zero, sub_self]

@[simp] lemma boundary_sq (z : Raw X) : boundary X (boundary X z) = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs => exact by rw [show FreeAbelianGroup.of xs = word xs from rfl,
      boundary_word, boundary_faces]
  | neg _ ih => rw [map_neg, map_neg, ih, neg_zero]
  | add _ _ ih ik => rw [map_add, map_add, ih, ik, add_zero]

/-- Degeneracy is adjacent equality, including when some other entries
remain distinct. -/
inductive Degenerate : List X → Prop
  | repeated (x : X) (xs : List X) : Degenerate (x::x::xs)
  | extend (x : X) {xs : List X} (h : Degenerate xs) : Degenerate (x::xs)

def degenerateChains (X : Type) : AddSubgroup (Raw X) :=
  AddSubgroup.closure {z | ∃ xs, Degenerate xs ∧ z = word xs}

lemma degenerate_word {xs : List X} (h : Degenerate xs) :
    word xs ∈ degenerateChains X :=
  AddSubgroup.subset_closure ⟨xs,h,rfl⟩

lemma prepend_degenerate (x : X) {z : Raw X} (h : z ∈ degenerateChains X) :
    prepend x z ∈ degenerateChains X := by
  apply map_of_span _ h
  rintro v ⟨xs,hx,rfl⟩
  rw [prepend_word]
  exact degenerate_word (.extend x hx)

lemma prepend_twice (x : X) (z : Raw X) : prepend x (prepend x z) ∈ degenerateChains X := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change prepend x (prepend x (word xs)) ∈ _
    rw [prepend_word, prepend_word]
    exact degenerate_word (.repeated x xs)
  | neg _ ih => rw [map_neg, map_neg]; exact AddSubgroup.neg_mem _ ih
  | add _ _ ih ik => rw [map_add, map_add]; exact AddSubgroup.add_mem _ ih ik

lemma faces_degenerate {xs : List X} (h : Degenerate xs) :
    faces xs ∈ degenerateChains X := by
  induction h with
  | repeated x xs =>
    rw [faces_cons, faces_cons, map_sub, prepend_word, sub_sub_cancel]
    exact prepend_twice x _
  | extend x h ih =>
    rw [faces_cons]
    exact AddSubgroup.sub_mem _ (degenerate_word h) (prepend_degenerate x ih)

lemma boundary_degenerate {z : Raw X} (h : z ∈ degenerateChains X) :
    boundary X z ∈ degenerateChains X := by
  apply map_of_span _ h
  rintro v ⟨xs,hx,rfl⟩
  rw [boundary_word]
  exact faces_degenerate hx

def removed (X : Type) : AddSubgroup (Raw X) :=
  AddSubgroup.closure {z | z = word [] ∨ z ∈ degenerateChains X}

lemma removed_nil : word [] ∈ removed X := AddSubgroup.subset_closure (.inl rfl)

lemma removed_degenerate : degenerateChains X ≤ removed X :=
  fun _ h => AddSubgroup.subset_closure (.inr h)

lemma boundary_removed : removed X ≤ (removed X).comap (boundary X) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z (rfl | hz)
  · rw [SetLike.mem_coe, AddSubgroup.mem_comap, boundary_word, faces_nil]
    exact AddSubgroup.zero_mem _
  · exact removed_degenerate (boundary_degenerate hz)

def emptyWeight (X : Type) : Raw X →+ ℤ :=
  FreeAbelianGroup.lift (fun xs => match xs with | [] => 1 | _::_ => 0)

@[simp] lemma empty_nil : emptyWeight X (word []) = 1 :=
  FreeAbelianGroup.lift_apply_of _ _

@[simp] lemma empty_cons (x : X) (xs : List X) : emptyWeight X (word (x::xs)) = 0 :=
  FreeAbelianGroup.lift_apply_of _ _

@[simp] lemma empty_prepend (x : X) (z : Raw X) : emptyWeight X (prepend x z) = 0 := by
  induction z using FreeAbelianGroup.induction_on with
  | zero => simp
  | of xs =>
    change emptyWeight X (prepend x (word xs)) = _
    rw [prepend_word, empty_cons]
  | neg _ ih => rw [map_neg,map_neg,ih,neg_zero]
  | add _ _ ih ik => rw [map_add,map_add,ih,ik,add_zero]

lemma empty_degenerate {z : Raw X} (h : z ∈ degenerateChains X) : emptyWeight X z = 0 := by
  apply AddMonoidHom.mem_ker.mp
  apply (AddSubgroup.closure_le _).mpr _ h
  rintro v ⟨xs,hx,rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
  cases hx <;> rw [empty_cons]

lemma aug_removed : removed X ≤ ((emptyWeight X).comp (boundary X)).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z (rfl | hz)
  · rw [SetLike.mem_coe, AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, boundary_word,
      faces_nil, map_zero]
  · exact empty_degenerate (boundary_degenerate hz)

def vertex (x : X) : ℤ →+ Raw X where
  toFun m := m • word [x]
  map_zero' := zero_smul _ _
  map_add' m n := add_smul m n _

/-- On raw chains a correction on the empty word is necessary. -/
def coneRaw (x : X) : Raw X →+ Raw X :=
  prepend x - (vertex x).comp (emptyWeight X)

lemma coneRaw_apply (x : X) (z : Raw X) :
    coneRaw x z = prepend x z - vertex x (emptyWeight X z) := rfl

@[simp] lemma coneRaw_nil (x : X) : coneRaw x (word []) = 0 := by
  rw [coneRaw_apply, prepend_word, empty_nil]
  change word [x] - (1:ℤ) • word [x] = 0
  rw [one_smul, sub_self]

@[simp] lemma coneRaw_cons (x y : X) (ys : List X) :
    coneRaw x (word (y::ys)) = word (x::y::ys) := by
  rw [coneRaw_apply, prepend_word, empty_cons, map_zero, sub_zero]

lemma coneRaw_removed (x : X) : removed X ≤ (removed X).comap (coneRaw x) := by
  apply (AddSubgroup.closure_le _).mpr
  rintro z (rfl | hz)
  · rw [SetLike.mem_coe, AddSubgroup.mem_comap, coneRaw_nil]
    exact AddSubgroup.zero_mem _
  · rw [SetLike.mem_coe, AddSubgroup.mem_comap, coneRaw_apply, empty_degenerate hz, map_zero,
      sub_zero]
    exact removed_degenerate (prepend_degenerate x hz)

abbrev Normal (X : Type) := Raw X ⧸ removed X

def q (X : Type) : Raw X →+ Normal X := QuotientAddGroup.mk' (removed X)

def simplex (xs : List X) : Normal X := q X (word xs)

@[simp] lemma simplex_nil : simplex ([] : List X) = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr removed_nil

lemma simplex_degenerate {xs : List X} (h : Degenerate xs) : simplex xs = 0 :=
  (QuotientAddGroup.eq_zero_iff _).mpr (removed_degenerate (degenerate_word h))

def d (X : Type) : Normal X →+ Normal X :=
  QuotientAddGroup.map (removed X) (removed X) (boundary X) boundary_removed

def cone (x : X) : Normal X →+ Normal X :=
  QuotientAddGroup.map (removed X) (removed X) (coneRaw x) (coneRaw_removed x)

def eps (X : Type) : Normal X →+ ℤ :=
  QuotientAddGroup.lift (removed X) ((emptyWeight X).comp (boundary X)) aug_removed

lemma d_q (z : Raw X) : d X (q X z) = q X (boundary X z) := rfl

lemma cone_q (x : X) (z : Raw X) : cone x (q X z) = q X (coneRaw x z) := rfl

lemma eps_q (z : Raw X) : eps X (q X z) = emptyWeight X (boundary X z) := rfl

lemma representative (z : Normal X) : ∃ t : Raw X, q X t = z :=
  QuotientAddGroup.mk'_surjective _ z

lemma d_sq (z : Normal X) : d X (d X z) = 0 := by
  obtain ⟨t,rfl⟩ := representative z
  rw [d_q,d_q,boundary_sq,map_zero]

def complex (X : Type) : Differential (Normal X) := ⟨d X, d_sq⟩

lemma eps_d (z : Normal X) : eps X (d X z) = 0 := by
  obtain ⟨t,rfl⟩ := representative z
  rw [d_q,eps_q,boundary_sq,map_zero]

@[simp] lemma eps_point (x : X) : eps X (simplex [x]) = 1 := by
  rw [simplex,eps_q,boundary_word,faces_cons,map_sub,empty_nil,empty_prepend,sub_zero]

@[simp] lemma eps_higher (x y : X) (ys : List X) : eps X (simplex (x::y::ys)) = 0 := by
  rw [simplex,eps_q,boundary_word,faces_cons,map_sub,empty_cons,empty_prepend,sub_zero]

@[simp] lemma d_point (x : X) : d X (simplex [x]) = 0 := by
  rw [simplex,d_q,boundary_word,faces_cons,faces_nil,map_zero,sub_zero]
  exact simplex_nil

@[simp] lemma cone_simplex (x y : X) (ys : List X) :
    cone x (simplex (y::ys)) = simplex (x::y::ys) := by
  rw [simplex, cone_q, coneRaw_cons]
  rfl

def augmentation (x : X) : Augmentation (complex X) ℤ where
  eps := eps X
  unit := (q X).comp (vertex x)
  kills := eps_d
  closed m := by
    change d X (q X (m • word [x])) = 0
    rw [map_zsmul, map_zsmul, show q X (word [x]) = simplex [x] from rfl, d_point, smul_zero]
  section_eq m := by
    change eps X (q X (m • word [x])) = m
    rw [map_zsmul, map_zsmul, show q X (word [x]) = simplex [x] from rfl, eps_point,
      zsmul_eq_mul, mul_one, Int.cast_id]

theorem contraction (x : X) (z : Normal X) :
    d X (cone x z) + cone x (d X z) = z - (augmentation x).unit (eps X z) := by
  obtain ⟨t,rfl⟩ := representative z
  have dropped (m : ℤ) : q X (boundary X (vertex x m)) = 0 := by
    change q X (boundary X (m • word [x])) = 0
    rw [map_zsmul, map_zsmul, ← d_q, show q X (word [x]) = simplex [x] from rfl,
      d_point, smul_zero]
  rw [cone_q,d_q,d_q,cone_q,eps_q,coneRaw_apply,coneRaw_apply,map_sub,boundary_prepend,
    map_sub,dropped,sub_zero,map_sub,map_sub]
  change _ = q X t - q X (vertex x (emptyWeight X (boundary X t)))
  abel


/-- A component chosen for coning. No topology on X enters this subgroup. -/
def supported (S : Set X) (n : ℕ) : AddSubgroup (Normal X) :=
  AddSubgroup.closure {z | ∃ xs, xs.length = n+1 ∧ (∀ x ∈ xs, x ∈ S) ∧ z = simplex xs}

lemma cone_supported {S : Set X} {x : X} (hx : x ∈ S)
    {n : ℕ} {z : Normal X} (h : z ∈ supported S n) :
    cone x z ∈ supported S (n+1) := by
  apply map_of_span _ h
  rintro w ⟨xs,l,mem,rfl⟩
  cases xs with
  | nil => simp at l
  | cons y ys =>
    rw [cone_simplex]
    refine AddSubgroup.subset_closure ⟨x::y::ys,by rw [List.length_cons,l],?_,rfl⟩
    intro u hu
    rcases List.mem_cons.mp hu with rfl|h'
    · exact hx
    · exact mem _ h'

lemma supported_eps {S : Set X} {n : ℕ} {z : Normal X} (h : z ∈ supported S (n+1)) :
    eps X z = 0 := by
  apply AddMonoidHom.mem_ker.mp
  apply (AddSubgroup.closure_le _).mpr _ h
  rintro w ⟨xs,l,mem,rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
  match xs with
  | [] => simp at l
  | [_] => simp at l
  | _::_::_ => exact eps_higher _ _ _

/-- Local filling in a chosen component. This is the augmented filling
hypothesis of local_cone on the tuple side. -/
theorem fill_augmented {S : Set X} {x : X} (hx : x ∈ S) (n : ℕ) :
    (augmentation x).Fills (supported S n) (supported S (n+1)) := by
  intro z hz dz ez
  change d X z = 0 at dz
  change eps X z = 0 at ez
  refine ⟨cone x z,cone_supported hx hz,?_⟩
  have h := contraction x z
  rw [dz,ez,map_zero,map_zero,add_zero,sub_zero] at h
  exact h

/-- The coefficient differential in a layer of basis degree k is
(-1)^k times the ordinary one. The primitive has the same sign. -/
theorem fill_shifted {S : Set X} {x : X} (hx : x ∈ S) (k n : ℕ) :
    Fills ((complex X).shift k) (supported S n ⊓ (eps X).ker) (supported S (n+1)) := by
  intro z hz dz
  change sign (Normal X) k (d X z) = 0 at dz
  have d0 : d X z = 0 := by
    rw [← sign_twice k (d X z),dz,map_zero]
  obtain ⟨w,hw,dw⟩ := fill_augmented hx n _ hz.1 d0 hz.2
  refine ⟨sign _ k w, sign_mem k hw, ?_⟩
  change sign _ k ((complex X).d (sign _ k w)) = z
  rw [sign_natural k (complex X).d,sign_twice,dw]

/-- In strictly positive coefficient degree no separate augmentation
condition is needed. -/
theorem fill_positive {S : Set X} {x : X} (hx : x ∈ S) (k n : ℕ) :
    Fills ((complex X).shift k) (supported S (n+1)) (supported S (n+2)) := by
  intro z hz dz
  exact fill_shifted hx k (n+1) z ⟨hz,supported_eps hz⟩ dz

/-- A signed sum of pairs in a single component meets the local
degree-zero augmentation condition. -/
theorem fill_vertex_pairs {S : Set X} {x : X} (hx : x ∈ S) (k : ℕ) :
    Fills ((complex X).shift k)
      (AddSubgroup.closure {z | ∃ u ∈ S, ∃ v ∈ S, z = simplex [u] - simplex [v]})
      (supported S 1) := by
  intro z hz dz
  apply fill_shifted hx k 0 z _ dz
  apply (AddSubgroup.closure_le _).mpr _ hz
  rintro w ⟨u,hu,v,hv,rfl⟩
  have point (y : X) (hy : y ∈ S) : simplex [y] ∈ supported S 0 :=
    AddSubgroup.subset_closure ⟨[y],rfl,by simpa using hy,rfl⟩
  refine ⟨AddSubgroup.sub_mem _ (point _ hu) (point _ hv), ?_⟩
  change eps X (simplex [u] - simplex [v]) = 0
  rw [map_sub,eps_point,eps_point,sub_self]

end FiniteOrderTools.Refinement.Tuples
