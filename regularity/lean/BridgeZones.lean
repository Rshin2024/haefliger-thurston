import BridgeBulk

/-! Along a vertical boundary every vertex is an existing vertex
or its left translate by a local entry. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp hiding some
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples Tensor
variable {G I J : Type} [Group G] {h : I → ℕ} {l : J → ℕ}
    {m n k p r q v : ℕ} {i : I} {j : J}
    {a b c u : G} {d f : Bool}

namespace Scale
variable {R : Scale G} {z y : Normal G} {o : Bool}
    {L T : Set G}

variable {x x' : Col I G} {y' : Col J G} {S : Tags I} {V : Tags J}
    {τ : I → Bool} {η : J → Bool}

open Relative
variable {Y : Matrix (shape G) l} {W : Acyclic Y} {w : Col (I × J) G}
    {t s : Pin (I × J) G}


def zone (R : Scale G) (I : Type) (k : ℕ) (a : G) : AddSubgroup (Col I G) :=
  full (fun t => R.near k false a (first t))

lemma inside {P : Set G} (i : I) (e : ∀ b ∈ P, R.near k false a b)
    (u : atom P n z) : single i z ∈ R.zone I k a := by
  obtain ⟨t,_,v,rfl⟩ := u
  apply full_single
  intro h
  exact e _ (v _ (List.head_mem _))

lemma near_product (i : I) (e : ∀ b ∈ L, R.near k false a b) (s : atom L n z)
    (g : R.word k f true m y) :
    single i (y*z) ∈ R.zone I (k+1) a := by
  obtain ⟨U,c,ys,a',w,rfl⟩ := g
  obtain ⟨xs,g,v,rfl⟩ := s
  let Q := fun x : G × G => x.1*x.2
  let P := Q '' (U ×ˢ L)
  have b : ∀ x ∈ P, R.near (k+1) false a x := by
    rintro y ⟨x,h,rfl⟩
    have u := R.mul (R.symm (c.localize rfl _ h.1)) (e _ h.2)
    rw [one_mul] at u
    exact u
  have q := induced_limited (T:=P) (f:=Q) (fun p t => ⟨p,t,rfl⟩)
    (pair_count ys xs m n a' g w v)
  exact (q.change (singleAddHom i) (Q:=fun z => z ∈ R.zone I (k+1) a)
    (fun _ e' => inside i b e')).mem _ (fun _ t => t)

lemma face_zone (i : I) (e : ∀ b ∈ L, R.near k false a b) (s : atom L n z) :
    single i (HaefligerThurston.Refinement.Tuples.d G z) ∈ R.zone I k a := by
  cases n with
  | zero =>
    obtain ⟨_,l,_,rfl⟩ := s
    rw [d_bottom (simplex_grade l),single_zero]
    exact AddSubgroup.zero_mem _
  | succ n =>
    exact ((d_limited s).change (singleAddHom i) (Q:=fun z => z ∈ R.zone I k a)
      (fun _ w => inside i e w)).mem _ (fun _ t => t)

lemma front_zone (i : I) (j : J) (e : ∀ b ∈ L, R.near k false a b) (s : atom L n z)
    (u : R.batch V l η k true (l j-1) (Y.row j)) :
    col i (Y.d (single j z)) ∈ R.zone (I × J) (k+1) a := by
  rw [Matrix.d,total_single,map_add,sign_column,sign_natural,col_single]
  apply AddSubgroup.add_mem
  · exact sign_mem _ (face_zone _ (fun b t => up (e b t)) s)
  · change ((col i).comp (Wall.act z)) (Y.row j) ∈ R.zone (I × J) (k+1) a
    apply Terms.mem u ((R.zone _ _ _).comap ((col i).comp (Wall.act z)))
    rintro _ ⟨j',x,m,_,w,_,rfl⟩
    rw [AddSubgroup.mem_comap,AddMonoidHom.comp_apply,act_single,col_single]
    exact near_product _ e s w

end Scale
end HaefligerThurston.Wall.Tuples.Bridge
