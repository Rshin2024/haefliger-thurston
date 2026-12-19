import FourierScopeFixed
/-!
# A finite cost for every individual old differential closure
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Scope
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative

variable {G I J : Type} [Group G] {D k l₀ n m p r v : ℕ}
  {s t i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I G} {y : Col J G} {w : Col (I × J) G} {a b : G}
  {S : Tags I} {V : Tags J} {τ : I → Bool} {η : J → Bool}
  {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
  {B : Subgroup G} {P : Wall.Price} {F : I → Prop}

def size (X : Matrix (shape G) h) : ℕ→I→ℕ
  | 0, i => (finite (X.row i)).choose
  | r+1, i => size X r i + ∑ j ∈ (X.row i).support, size X r j

def amount (X : Matrix (shape G) h) (i : I) := size X (h i) i

lemma size_mono (X : Matrix (shape G) h) (i : I) : Monotone (fun r => size X r i) :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

lemma cost_row (X : Matrix (shape G) h) (i : I) : Terms piece (amount X i) (X.row i) :=
  (finite _).choose_spec.enlarge (size_mono X i (Nat.zero_le _))

lemma cost_child {j : I} (w : j ∈ (X.row i).support) : amount X j ≤ amount X i := by
  have e := low_iff.mp (X.small i) j w
  have a : h j≤h i-1 := by omega
  apply (size_mono X j a).trans
  have u : size X (h i-1) j ≤ ∑ u ∈ (X.row i).support, size X (h i-1) u :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) w
  exact u.trans ((Nat.le_add_left _ (size X (h i-1) i)).trans
    (show size X (h i-1+1) i ≤ amount X i by rw [Nat.sub_add_cancel (by omega : 1≤h i)];exact le_rfl))

def tags (X : Matrix (shape G) h) (P : Wall.Price) (F : I→Prop) : Tags I where
  ok k i := F i ∧ amount X i ≤ P.w k
  mono e a := ⟨a.1,a.2.trans (P.mono e)⟩

lemma slot_of_pin {u : Pin I G}
    (w : u ∈ (pack x).support) (d : x ∈ graded (shape G) h n)
    (v : x ∈ allowed B F) (s : ∀ i ∈ x.support, F i → S.ok k i)
    (f o : Bool) :
    (scale B P).slot S h (fun _ => f) k o n (atomOf u) := by
  obtain ⟨hi,hg⟩ := full_mem v w
  have he := full_mem (full_grade d) w
  have hl := List.length_pos_iff.mpr u.2.property.1
  exact ⟨u.1,_,u.2.val.length-1,s _ (pin_index w) hi,⟨B,good P k f o (Set.Subset.refl _),
    _,by omega,hg,rfl⟩,by omega,rfl⟩

theorem rows (u : Closed B F X) (P : Wall.Price) (p : ℕ) :
    (scale B P).Rows (tags X P F) h (fun _ => false) X.row p 0 := by
  intro k i _ a
  have v := u i a.1
  have he := a.2
  have f := cost_row X i
  have hp : pure (piece (I:=I) (G:=G)) := fun _ h => h
  have w : Terms ((scale B P).slot (Scale.limit (tags X P F) (fun _ => false) false)
      h (fun _ => false) k false (h i-1)) (amount X i*1) (X.row i) := by
    apply active_map hp f (AddMonoidHom.id _)
    intro t ht _
    apply Terms.single
    exact slot_of_pin (S:=Scale.limit (tags X P F) (fun _ => false) false) (k:=k) (P:=P) ht (X.homogeneous i) v
      (fun _ hj h => ⟨⟨h,(cost_child hj).trans he⟩,id⟩) false false
  rw [mul_one] at w
  exact w.enlarge he

end HaefligerThurston.Fourier.Tower.Scope
