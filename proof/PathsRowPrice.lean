import PathsPlotPrice

/-!
# The surviving arrow occurrences and the width of expansion

Delete every signed occurrence whose normalized arrow was canceled.
This only decreases the width and restores the exact edge and degree
tests needed for the recursive row estimate.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Wall Finsupp Refinement Refinement.Tuples
open scoped Classical

variable {I K M A : Type} [AddCommGroup M] [Ring A] {D : DGA A} {L : Shape D}
  {E : Alphabet L K} {W : Left L M} {N R n d b t l : ℕ} {h : I → ℕ} {X : Matrix L h}

namespace Alphabet
variable (E : Alphabet L K)

def item (v : I →₀ A) : Prop := ∃ i k, single i (E.atom k) = v

def active (v u : I →₀ A) : Prop :=
  ∃ i k, k ∈ (E.coord (v i)).support ∧ single i (E.atom k) = u

def selectRow (v : I →₀ A) : (I →₀ A) →+ I →₀ A :=
  liftAddHom fun i => E.lift fun k =>
    if k ∈ (E.coord (v i)).support then single i (E.atom k) else 0

lemma select_single (v : I →₀ A) (i : I) (k : K) :
    E.selectRow v (single i (E.atom k)) =
      if k ∈ (E.coord (v i)).support then single i (E.atom k) else 0 := by
  rw [selectRow,liftAddHom_apply_single,E.lift_atom]

lemma select_row (v : I →₀ A) : E.selectRow v v = v := by
  apply each_eq _ (AddMonoidHom.id _)
  intro i _
  have w := congrArg (singleAddHom i : A →+ I →₀ A) (E.unpack (v i))
  rw [selectRow,liftAddHom_apply_single]
  refine Eq.trans ?_ w
  unfold lift
  simp only [AddMonoidHom.comp_apply,LinearMap.toAddMonoidHom_coe,linearCombination_apply,
    Finsupp.sum,map_sum,map_zsmul]
  exact Finset.sum_congr rfl fun k hk => by rw [ite_eq_left hk];rfl

lemma active_terms {v : I →₀ A} (e : Terms E.item b v) : Terms (E.active v) b v := by
  have u : Terms (E.active v) (b*1) (E.selectRow v v) := by
    apply e.map
    rintro _ ⟨i,k,rfl⟩
    rw [E.select_single];split
    · exact .single ⟨i,k,by assumption,rfl⟩
    · exact Terms.empty
  rwa [E.select_row,mul_one] at u

lemma active_mem {v : I →₀ A} {i : I} {k : K} (e : k ∈ (E.coord (v i)).support) :
    i ∈ v.support := by
  by_contra h
  rw [Finsupp.notMem_support_iff.mp h,map_zero,support_zero] at e
  exact Finset.notMem_empty _ e

end Alphabet

def RowCap (E : Alphabet L K) (X : Matrix L h) (s : Levels I) (l t b : ℕ) :=
  ∀ i, Near t l (s.stage i) → Terms E.item b (X.row i)

namespace Price
variable (P : Price E W N R) {s : Levels I}

lemma expand_price (a : Nearby X s.stage s.width) (e : RowCap E X s l (t+s.width*n) b)
    (one : 1 ≤ b) (i : I) (hi : h i ≤ n) (f : Near (t+s.width*(n-h i)) l (s.stage i))
    {z : M} (m : P.mark d z) :
    Terms (P.Token E.wt (h i+d)) (b^(h i)) (E.expand X i z) := by
  induction i using descending X with
  | step i ih =>
    by_cases r : h i = 0
    · rw [E.expand_zero X i r,r,pow_zero]
      exact Terms.single (P.mark_token E.wt (i,[]) m)
    have w := e i (f.widen (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.sub_le _ _)) _))
    have pw : b^(h i) = b * b^(h i-1) := by
      conv_lhs => rw [show h i = (h i-1)+1 by omega,pow_succ']
    rw [E.expand_insert X i r,pw]
    apply (E.active_terms w).map
    rintro _ ⟨j,k,u,rfl⟩
    have g := E.active_mem u
    have hji := low_iff.mp (X.small i) j g
    have g' := (degree_entry (X.homogeneous i) j g).2
    have y := E.graded_index g' u
    have u' : Near (t+s.width*(n-h j)) l (s.stage j) := by
      apply (f.join (a _ _ g)).widen
      rw [add_assoc,← Nat.mul_succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
    have q := ih j g (hji.le.trans hi) u'
    rw [E.insert_single,show h i+d = E.degree k+1+(h j+d) by omega]
    exact (P.wt_head i k q).enlarge (Nat.pow_le_pow_right one (by omega))

lemma paths_price (a : Nearby X s.stage s.width) (e : RowCap E X s l (t+s.width*n) b)
    (one : 1 ≤ b) {u : I →₀ M} (w : Terms (P.input h n) d u)
    (f : ∀ i ∈ u.support, Near t l (s.stage i)) :
    Terms (P.Token E.wt n) (d*b^n) (E.paths X u) := by
  have y : Terms (fun v => ∃ i z k, P.mark k z ∧ h i+k=n ∧ single i z=v ∧
      Near t l (s.stage i)) d u := by
    apply on_support w
    rintro _ ⟨i,z,k,r,l,rfl⟩
    exact ⟨_,_,rfl,fun hi => ⟨_,_,_,r,l,rfl,f i hi⟩⟩
  apply y.map
  rintro _ ⟨i,z,k,r,g,rfl,q⟩
  rw [E.paths_single]
  have hi : h i ≤ n := by omega
  have p := (P.expand_price a e one i hi (q.widen (Nat.le_add_right _ _)) r).enlarge
    (Nat.pow_le_pow_right one hi)
  rwa [g] at p

end Price
end HaefligerThurston.Paths
