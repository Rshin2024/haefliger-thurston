import PathsBoundaryPrice
import DiagramLeft
import WallAdjust

/-!
# Concrete prices for normalized arrow plots and vertical orbits

The common price N+1+2^N is obtained directly from lengths of face
lists and the binomial shuffle count. The vertical labels here are
orbits of individual simplices. Kernel changes of basis are separate.
-/

noncomputable section
namespace HaefligerThurston.Paths.Plots
open Diagram Refinement Refinement.Tuples
open scoped Diagram Classical

variable {G H A B : Type} [Monoid G] [Monoid H] [Monoid A] [Monoid B]
  {π : G →* A} {ρ : H →* B} {n m k N : ℕ} {a b : Chains π}

def fee (N : ℕ) := N+1+2^N

lemma basic_letter (e : basic π n a) : a = 0 ∨ Letter (alphabet π) n a := by
  obtain ⟨X,F,l,r,rfl⟩ := e
  rw [draw_list]
  by_cases h : erased (label F l)
  · exact .inl (erase h)
  exact .inr ⟨⟨_,h⟩,by change l.length-1=n;omega,rfl⟩

lemma letter_basic (k : Label π) : basic π ((alphabet π).degree k) ((alphabet π).atom k) := by
  obtain ⟨⟨t,F⟩,h⟩ := k
  have b := nonempty π ⟨⟨t,F⟩,h⟩
  change 0<t at b
  refine ⟨Fin t,F,whole t,?_,(standard_draw F).symm⟩
  change (whole t).length = t-1+1
  rw [whole,List.length_ofFn];omega

lemma eliminate (t : Terms (basic π n) k a) :
    Terms (Letter (alphabet π) n) k a := by
  have e : Terms (Letter (alphabet π) n) (k*1) ((AddMonoidHom.id _) a) := by
    apply t.map
    intro b hb
    rw [AddMonoidHom.id_apply]
    rcases basic_letter hb with rfl|h
    · exact Terms.empty
    exact Terms.single h
  rwa [mul_one,AddMonoidHom.id_apply] at e

lemma unit_letter (π : G →* A) : Letter (alphabet π) 0 1 := by
  have w : basic π 0 1 := ⟨Unit,Family.point π Unit 1,[()],rfl,rfl⟩
  rcases basic_letter w with e|v
  · have b := congrArg (ring π).e e
    rw [map_one,map_zero] at b
    contradiction
  exact v

lemma letter_aug (k : Label π) :
    (ring π).e ((alphabet π).atom k) = 0 ∨ (ring π).e ((alphabet π).atom k) = 1 := by
  obtain ⟨X,F,l,r,e⟩ := letter_basic k
  change eps G (Diagram.P π ((alphabet π).atom k)) = 0 ∨ eps G (Diagram.P π ((alphabet π).atom k)) = 1
  rw [e,vertex_draw,eps_map]
  cases l with
  | nil => simp at r
  | cons x xs => cases xs <;> simp

lemma basic_face (e : basic π n a) (l : n ≤ N) : Terms (basic π (n-1)) (fee N) (D π a) := by
  obtain ⟨X,F,v,r,rfl⟩ := e
  rw [d_draw]
  cases n with
  | zero => rw [d_bottom (simplex_grade r),map_zero]; exact Terms.empty
  | succ d =>
    have b := d_limited (show Tuples.atom Set.univ (d+1) (simplex v) from
      ⟨v,r,fun _ _ => Set.mem_univ _,rfl⟩)
    apply (b.enlarge (show d+2 ≤ fee N by unfold fee;exact (Nat.succ_le_succ l).trans (Nat.le_add_right _ _))).change
    rintro _ ⟨w,h,_,rfl⟩
    exact ⟨X,F,w,h,rfl⟩

lemma basic_mul (e : basic π n a) (u : basic π m b) (l : n+m ≤ N) :
    Terms (basic π (n+m)) (fee N) (a*b) := by
  obtain ⟨X,F,v,r,rfl⟩ := e
  obtain ⟨Y,J,w,s,rfl⟩ := u
  rw [times]
  have t := pair_count v w n m r s (S:=Set.univ) (T:=Set.univ) (by simp) (by simp)
  have d : (n+m).choose n ≤ fee N := (Nat.choose_le_two_pow _ _).trans
    ((Nat.pow_le_pow_right (by decide : 1 ≤ 2) l).trans (Nat.le_add_left _ _))
  apply (t.enlarge d).change
  rintro _ ⟨l,h,_,rfl⟩
  exact ⟨_,_,l,h,rfl⟩

def mark (ρ : H →* B) (n : ℕ) (z : Orbit ρ) := ∃ a, basic ρ n a ∧ orbit ρ a = z

def price (f : Morph π ρ) (N : ℕ) : Price (alphabet π) f.left N (fee N) where
  pos := (Nat.succ_pos N).trans_le (Nat.le_add_right _ _)
  mark := mark ρ
  grade := by
    rintro n _ ⟨a,h,rfl⟩
    exact ⟨a,AddSubgroup.subset_closure h,rfl⟩
  unit := unit_letter _
  aug := letter_aug
  mul k j l := eliminate (basic_mul (letter_basic k) (letter_basic j) l)
  arrow k l := eliminate (basic_face (letter_basic k) l)
  act := by
    rintro k d _ l ⟨a,h,rfl⟩
    rw [f.act_orbit]
    have t : basic ρ ((alphabet π).degree k) (f.apply ((alphabet π).atom k)) := by
      obtain ⟨X,F,v,r,e⟩ := letter_basic k
      rw [e,f.on_draw];exact ⟨X,f.send F,v,r,rfl⟩
    exact (basic_mul t h l).change (orbit ρ) (fun a g => ⟨a,g,rfl⟩)
  face := by
    rintro d _ l ⟨a,h,rfl⟩
    change Terms _ _ (face ρ (orbit ρ a))
    rw [face_orbit]
    exact (basic_face h l).change (orbit ρ) (fun a g => ⟨a,g,rfl⟩)

end HaefligerThurston.Paths.Plots
