import FiniteDirect.RefinementProduct

/-!
# Face and shuffle occurrences before normalization

These statements apply to a list of ordered pairs as well as to a
single list. Projecting a common list of pairs therefore realizes
the same face or shuffle index in both terms, including terms for
which one projection is degenerate.
-/

namespace FiniteOrderTools.Refinement.Tuples

variable {X Y U V A : Type} [AddCommGroup A]

inductive Face : List X → List X → Prop
  | drop (x : X) (xs : List X) : Face (x::xs) xs
  | keep (x : X) {xs us} (h : Face xs us) : Face (x::xs) (x::us)

lemma Face.length {xs us : List X} (h : Face xs us) : us.length + 1 = xs.length := by
  induction h with
  | drop => rfl
  | keep _ _ ih => simp only [List.length_cons,ih]

lemma Face.mem {xs us : List X} (h : Face xs us) {x : X} (hx : x ∈ us) : x ∈ xs := by
  induction h with
  | drop => exact List.mem_cons_of_mem _ hx
  | keep _ _ ih =>
    rcases List.mem_cons.mp hx with rfl|h'
    · simp
    · exact List.mem_cons_of_mem _ (ih h')

inductive Path : List X → List Y → List (X × Y) → Prop
  | last (x : X) (y : Y) : Path [x] [y] [(x,y)]
  | first (x : X) (y : Y) {xs ys us} (h : Path xs (y::ys) us) :
      Path (x::xs) (y::ys) ((x,y)::us)
  | second (x : X) (y : Y) {xs ys us} (h : Path (x::xs) ys us) :
      Path (x::xs) (y::ys) ((x,y)::us)

lemma Path.length {xs : List X} {ys : List Y} {us} (h : Path xs ys us) :
    us.length + 1 = xs.length + ys.length := by
  induction h with
  | last => rfl
  | first _ _ _ ih => simp only [List.length_cons] at *; omega
  | second _ _ _ ih => simp only [List.length_cons] at *; omega

lemma Path.start {x : X} {y : Y} {xs ys us} (h : Path (x::xs) (y::ys) us) :
    ∃ v, us = (x,y)::v := by
  cases h <;> exact ⟨_,rfl⟩

lemma Path.mem {xs : List X} {ys : List Y} {us} (h : Path xs ys us)
    {p : X × Y} (hp : p ∈ us) : p.1 ∈ xs ∧ p.2 ∈ ys := by
  induction h with
  | last x y =>
    rw [List.mem_singleton] at hp
    subst p
    simp
  | first x y _ ih =>
    rcases List.mem_cons.mp hp with rfl|h'
    · simp
    · exact ⟨List.mem_cons_of_mem _ (ih h').1,(ih h').2⟩
  | second x y _ ih =>
    rcases List.mem_cons.mp hp with rfl|h'
    · simp
    · exact ⟨(ih h').1,List.mem_cons_of_mem _ (ih h').2⟩

/-- The last vertex in any shuffle is determined before choosing the path. -/
lemma Path.last_vertex {xs : List X} {ys : List Y} {us} (h : Path xs ys us)
    (x : X) (y : Y) (p : X × Y) :
    us.getLastD p = (xs.getLastD x,ys.getLastD y) := by
  induction h generalizing x y p with
  | last => rfl
  | first u v _ ih =>
    rw [List.getLastD_cons,List.getLastD_cons (b := u),ih u y]
  | second u v _ ih =>
    rw [List.getLastD_cons,List.getLastD_cons (b := v),ih x v]

/-- The corresponding summand subgroups retain terms that subsequently
cancel in the normalized quotient. -/
def words (P : List X → Prop) : AddSubgroup (Raw X) :=
  AddSubgroup.closure {z | ∃ xs, P xs ∧ z = word xs}

lemma word_mem {P : List X → Prop} {xs : List X} (h : P xs) : word xs ∈ words P :=
  AddSubgroup.subset_closure ⟨xs,h,rfl⟩

lemma map_words {P : List X → Prop} {T : AddSubgroup A} {f : Raw X →+ A}
    (h : ∀ xs, P xs → f (word xs) ∈ T) {z : Raw X} (hz : z ∈ words P) : f z ∈ T := by
  apply map_of_span _ hz
  rintro v ⟨xs,hx,rfl⟩
  exact h xs hx

lemma prepend_words {P Q : List X → Prop} {x : X}
    (h : ∀ xs, P xs → Q (x::xs)) {z : Raw X} (hz : z ∈ words P) :
    prepend x z ∈ words Q := by
  apply map_words _ hz
  intro xs hx
  rw [prepend_word]
  exact word_mem (h _ hx)

theorem faces_words (xs : List X) : faces xs ∈ words (Face xs) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [faces_cons]
    exact AddSubgroup.sub_mem _ (word_mem (.drop _ _))
      (prepend_words (fun _ h => Face.keep x h) ih)

theorem shuffle_words (xs : List X) (ys : List Y) : shuffle xs ys ∈ words (Path xs ys) := by
  match xs,ys with
  | [],_ => simp
  | _::_,[] => simp
  | x::xs,y::ys =>
    have h₁ := shuffle_words xs (y::ys)
    have h₂ := shuffle_words (x::xs) ys
    rw [shuffle_cons,map_add,map_add,sign_natural]
    refine AddSubgroup.add_mem _ (AddSubgroup.add_mem _ ?_ (sign_mem _ ?_)) ?_
    · exact prepend_words (fun _ p => Path.first x y p) h₁
    · exact prepend_words (fun _ p => Path.second x y p) h₂
    · cases xs <;> cases ys <;> simp [terminal]
      exact word_mem (.last _ _)
termination_by xs.length + ys.length

lemma reindex_terminal (f : X → U) (g : Y → V) (xs : List X) (ys : List Y) :
    reindex (Prod.map f g) (terminal xs ys) = terminal (xs.map f) (ys.map g) := by
  cases xs <;> cases ys <;> simp [terminal]

theorem reindex_shuffle (f : X → U) (g : Y → V) (xs : List X) (ys : List Y) :
    reindex (Prod.map f g) (shuffle xs ys) = shuffle (xs.map f) (ys.map g) := by
  match xs,ys with
  | [],_ => simp
  | _::_,[] => simp
  | x::xs,y::ys =>
    have h₁ := reindex_shuffle f g xs (y::ys)
    have h₂ := reindex_shuffle f g (x::xs) ys
    rw [shuffle_cons,reindex_prepend,map_add (reindex _),map_add (reindex _),sign_natural,h₁,h₂,reindex_terminal]
    rw [List.map_cons,List.map_cons,shuffle_cons,List.length_map]
    rfl
termination_by xs.length + ys.length

/-- Degree and component support of the shuffle product. -/
theorem pair_supported {S : Set X} {T : Set Y} {n m : ℕ} {z : Normal X} {w : Normal Y}
    (hz : z ∈ supported S n) (hw : w ∈ supported T m) :
    pair z w ∈ supported (S ×ˢ T) (n+m) := by
  induction hz using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih => rw [map_neg,AddMonoidHom.neg_apply]; exact AddSubgroup.neg_mem _ ih
  | add _ _ _ _ ih ik =>
    rw [map_add,AddMonoidHom.add_apply]
    exact AddSubgroup.add_mem _ ih ik
  | mem u h =>
    obtain ⟨xs,lx,mx,rfl⟩ := h
    apply map_of_span _ hw
    rintro v ⟨ys,ly,my,rfl⟩
    rw [pair_simplex]
    apply map_words _ (shuffle_words xs ys)
    intro us p
    have l := p.length
    refine AddSubgroup.subset_closure ⟨us,by omega,?_,rfl⟩
    exact fun _ h' => ⟨mx _ (p.mem h').1,my _ (p.mem h').2⟩

end FiniteOrderTools.Refinement.Tuples
