import PathsGuideStage

/-!
# Signed directed expansion with the old coefficient unchanged

The witness for an arrow is checked before any cancellation.
Each summand descends in height, even if a given letter cancels
against another occurrence of that same letter.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Refinement Refinement.Tuples
open Finsupp (single singleAddHom)
open scoped Classical

variable {I J K A M : Type} [Ring A] [AddCommGroup M] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N F r d n b c k l : ℕ} {p : Key I K} {z : M}
  {T : Motion E I N F} {s : Levels I} {h : I → ℕ} {X : Matrix L h}

namespace Motion
variable (T : Motion E I N F)

def rowAtom (s : Levels I) (h : I → ℕ) (i : I) (v : I →₀ A) :=
  ∃ j k, T.edge i j k ∧ h j+E.degree k+1=h i ∧ Near s.width (s.stage i) (s.stage j) ∧
    single j (E.atom k) = v

def Cap (X : Matrix L h) (s : Levels I) (l t b : ℕ) :=
  ∀ i, Near t l (s.stage i) → Terms (T.rowAtom s h i) b (X.row i)

lemma expansion (e : T.Cap X s l (2*(s.width*N)) b) (one : 1 ≤ b) (i : I)
    (hi : h i ≤ N) (near : Near (s.width*N+s.width*(N-h i)) l (s.stage i)) (z : M) :
    Terms (T.packet id z i E.wt (h i)) (b^(h i)) (E.expand X i z) := by
  induction i using (measure h).wf.induction with
  | h i ih =>
    by_cases v : h i=0
    · rw [E.expand_zero X i v,v,pow_zero]
      exact Terms.single (T.root_packet id z i E.wt)
    have t := e i (near.widen (by
      rw [two_mul];exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))
    have pw : b^(h i)=b*b^(h i-1) := by
      conv_lhs => rw [show h i=(h i-1)+1 by omega,pow_succ']
    rw [E.expand_insert X i v,pw]
    apply t.map
    rintro _ ⟨j,k,m,d,a,rfl⟩
    have f : Near (s.width*N+s.width*(N-h j)) l (s.stage j) := by
      apply (near.join a).widen
      rw [add_assoc,← Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    have u := ih j (show h j<h i by omega) (by omega) f
    rw [E.insert_single,show h i=E.degree k+1+h j by omega]
    exact (T.packet_wt id (i:=i) (j:=j) m u).enlarge (Nat.pow_le_pow_right one (by omega))

end Motion

namespace Guide
variable (G : Guide T W)

def input (h : I → ℕ) (u : I →₀ M) :=
  ∃ i z d, G.mark (N+1) i d z ∧ h i+d=N ∧ single i z=u

lemma input_grade {u : I →₀ M} (e : Terms (G.input h) n u) : u ∈ W.totalGrade h N := by
  apply e.mem
  rintro _ ⟨i,z,d,t,w,rfl⟩
  exact W.single_grade w (G.grade le_rfl (by omega) t)

lemma paths_price (e : T.Cap X s l (2*(s.width*N)) b) (one : 1 ≤ b)
    {u : I →₀ M} (w : Terms (G.input h) n u)
    (near : ∀ i ∈ u.support, Near (s.width*N) l (s.stage i)) :
    Terms (T.stamp id (G.mark (N+1)) E.wt N) (n*b^N) (E.paths X u) := by
  have y : Terms (fun v => ∃ i z d, G.mark (N+1) i d z ∧ h i+d=N ∧ single i z=v ∧
      Near (s.width*N) l (s.stage i)) n u := by
    apply on_support w
    rintro _ ⟨i,z,d,t,a,rfl⟩
    exact ⟨_,_,rfl,fun hi => ⟨_,_,_,t,a,rfl,near i hi⟩⟩
  apply y.map
  rintro _ ⟨i,z,d,t,a,rfl,u⟩
  rw [E.paths_single]
  have hi : h i ≤ N := by omega
  have m := T.expansion e one i hi (u.widen (Nat.le_add_right _ _)) z
  have v := T.stamp_of_packet id (g:=G.mark (N+1)) t m
  rw [a] at v
  exact v.enlarge (Nat.pow_le_pow_right one hi)

end Guide
end HaefligerThurston.Paths
