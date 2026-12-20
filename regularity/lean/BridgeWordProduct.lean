import BridgeLocalInput

/-! Products, translation and the ordinary cone in the two-scale
coefficient tests. -/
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


lemma word.mul (s : R.word k f o n z) (t : R.word k f o m y) :
    Terms (R.word (k+1) f o (n+m)) (2^(n+m)) (z*y) := by
  obtain ⟨U,c,xs,e,r,rfl⟩ := s
  obtain ⟨V,g,ys,a,w,rfl⟩ := t
  let W := (fun q : G × G => q.1*q.2) '' (U ×ˢ V)
  have h : R.Good (k+1) f o W := by
    constructor
    · rintro _ ⟨x,b,rfl⟩ _ ⟨y,d,rfl⟩
      exact R.mul (c.close _ b.1 _ d.1) (g.close _ b.2 _ d.2)
    · rintro l _ ⟨x,b,rfl⟩
      have t := R.mul (c.localize l _ b.1) (g.localize l _ b.2)
      rw [one_mul] at t
      exact t
  apply ((pair_count xs ys n m e a r w).enlarge (Nat.choose_le_two_pow _ _)).change
    (induced (fun q : G × G => q.1*q.2))
  exact fun _ p => ⟨W,h,Coords.pushed_atom (fun q t => ⟨q,t,rfl⟩) p⟩

lemma word.cone (s : R.word k f true n z) :
    R.word k false true (n+1) (HaefligerThurston.Refinement.Tuples.cone 1 z) := by
  obtain ⟨U,d,l,e,w,rfl⟩ := s
  have h : R.Good k false true (Insert.insert 1 U) := by
    constructor
    · intro x hx y hy
      rcases Set.mem_insert_iff.mp hx with rfl|p
      · rcases Set.mem_insert_iff.mp hy with rfl|v
        · exact R.weak (R.unit _)
        · exact R.symm (d.localize rfl _ v)
      · rcases Set.mem_insert_iff.mp hy with rfl|v
        · exact d.localize rfl _ p
        · exact R.weak (d.close _ p _ v)
    · rintro _ x hx
      rcases Set.mem_insert_iff.mp hx with rfl|v
      · exact R.weak (R.unit _)
      · exact d.localize rfl _ v
  cases l with
  | nil => simp at e
  | cons x xs =>
    rw [cone_simplex]
    refine ⟨_,h,_,by rw [List.length_cons,e],?_,rfl⟩
    intro y hy
    exact Set.mem_insert_iff.mpr ((List.mem_cons.mp hy).imp_right (w y))

lemma word.right (s : R.word k f o n z) (c : R.near k true a a) :
    R.word (k+1) f false n (z * simplex [a]) := by
  obtain ⟨U,g,u⟩ := s
  rw [show z * simplex [a] = induced (fun x => x*a) z from product_right ..]
  refine ⟨(fun x => x*a) '' U,⟨?_,by simp⟩,Coords.pushed_atom (fun _ h => ⟨_,h,rfl⟩) u⟩
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
  exact Scale.right (g.close _ hx _ hy) c

end Scale
end HaefligerThurston.Wall.Tuples.Bridge
