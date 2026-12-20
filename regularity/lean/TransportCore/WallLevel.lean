import FiniteDirect.RefinementPaths

/-! A normalized chain supported on tuples with one prescribed first
vertex is determined by its boundary and augmentation. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}

def based (x : X) : AddSubgroup (Normal X) :=
  AddSubgroup.closure {z | ∃ t, z = simplex (x::t)}

lemma head_simplex (x : X) (xs : List X) : simplex (x::xs) ∈ based x :=
  AddSubgroup.subset_closure ⟨xs,rfl⟩

lemma cone_based {x : X} {z : Normal X} (h : z ∈ based x) : cone x z = 0 := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨ys,rfl⟩ := h
    rw [cone_simplex]
    exact simplex_degenerate (.repeated ..)
  | zero => simp
  | neg _ _ ih => rw [map_neg,ih,neg_zero]
  | add _ _ _ _ ih ik => rw [map_add,ih,ik,add_zero]

lemma based_ext {x : X} {a b : Normal X} (ha : a ∈ based x) (hb : b ∈ based x)
    (e : d X a = d X b) (p : eps X a = eps X b) : a = b := by
  have j := contraction x (a-b)
  rw [cone_based ((based x).sub_mem ha hb),map_zero,map_sub,e,sub_self,map_zero,
    map_sub,p,sub_self,map_zero,sub_zero,zero_add] at j
  exact sub_eq_zero.mp j.symm

lemma pair_based {x : X} {y : Y} {a : Normal X} {b : Normal Y}
    (ha : a ∈ based x) (hb : b ∈ based y) : pair a b ∈ based (x,y) := by
  induction ha using AddSubgroup.closure_induction with
  | zero => simp
  | neg _ _ ih => rw [map_neg,AddMonoidHom.neg_apply];exact AddSubgroup.neg_mem _ ih
  | add _ _ _ _ ih ik =>
    rw [map_add,AddMonoidHom.add_apply]
    exact AddSubgroup.add_mem _ ih ik
  | mem _ h =>
    obtain ⟨xs,rfl⟩ := h
    apply map_of_span _ hb
    rintro _ ⟨ys,rfl⟩
    rw [pair_simplex]
    apply map_words _ (shuffle_words _ _)
    intro us p
    obtain ⟨v,rfl⟩ := p.start
    exact head_simplex _ _

lemma induced_based (f : X → Y) {x : X} {a : Normal X} (h : a ∈ based x) :
    induced f a ∈ based (f x) := by
  apply map_of_span _ h
  rintro _ ⟨t,rfl⟩
  rw [induced_simplex,List.map_cons]
  exact head_simplex _ _

abbrev level (X : Type) (n : ℕ) := supported (Set.univ : Set X) n

lemma simplex_grade {l : List X} (e : l.length = n+1) : simplex l ∈ level X n :=
  AddSubgroup.subset_closure ⟨l,e,fun _ _ => Set.mem_univ _,rfl⟩

lemma induced_level (f : X → Y) {a : Normal X} (h : a ∈ level X n) :
    induced f a ∈ level Y n := by
  apply map_of_span _ h
  rintro _ ⟨l,e,_,rfl⟩
  rw [induced_simplex]
  exact simplex_grade (by rw [List.length_map,e])

lemma pair_level {a : Normal X} {b : Normal Y} (h : a ∈ level X n) (k : b ∈ level Y m) :
    pair a b ∈ level (X × Y) (n+m) := by
  simpa only [Set.univ_prod_univ] using pair_supported h k

lemma level_eps {a : Normal X} (h : a ∈ level X n) (e : 0 < n) : eps X a = 0 := by
  cases n with
  | zero => omega
  | succ n => exact supported_eps h

lemma d_level {a : Normal X} (h : a ∈ level X (n+1)) : d X a ∈ level X n := by
  apply map_of_span _ h
  rintro _ ⟨l,e,_,rfl⟩
  rw [simplex,d_q,boundary_word]
  apply map_words _ (faces_words _)
  intro t p
  exact simplex_grade (by have := p.length;omega)

lemma d_bottom {a : Normal X} (h : a ∈ level X 0) : d X a = 0 := by
  induction h using AddSubgroup.closure_induction with
  | mem _ h =>
    obtain ⟨l,e,_,rfl⟩ := h
    obtain ⟨x,rfl⟩ := List.length_eq_one_iff.mp e
    exact d_point _
  | zero => simp
  | neg _ _ ih => simp [ih]
  | add _ _ _ _ ih ik => simp [ih,ik]

end FiniteOrderTools.Refinement.Tuples
