import FourierAgeChange
/-!
# The only comparison at equal total degree is the unit
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Age
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative

variable {G I J : Type} [Group G] {R : Scale G} {D k l₀ n m p r v : ℕ}
  {s t i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I G} {y : Col J G} {w : Col (I × J) G} {a : G} {U : Set G}
  {S : Tags I} {V : Tags J} {τ : I → Bool} {η : J → Bool}
  {X : Matrix (shape G) h} {Y : Matrix (shape G) l} {W : Acyclic Y}
  {g : I × J → Col (I × J) G} {u : Pin (I × J) G}

namespace Rule
variable {B : Rule R I D}

lemma pin_drop {u : Pin I G} (f : x ∈ low (Normal G) h n)
    (e : u ∈ (pack x).support) : h u.1 < n := by
  have hu := pin_low f e
  apply low_iff.mp hu
  rw [mem_support_iff,atomOf,single_eq_same]
  intro a
  have hy : atomOf u = 0 := by rw [atomOf,a,single_zero]
  have he := pack_atom u
  rw [hy,map_zero] at he
  exact one_ne_zero (by simpa using (congrArg (fun x => x u) he).symm : (1:ℤ)=0)

variable (X : Matrix (shape G) h) {b' : Mark Y} (A : Contraction b')

theorem comparison_degree {t : Pin I G} (i : I) (j : J)
    (e : t ∈ (pack ((change X A).compare (node G (i,j)))).support) :
    h t.1 < h i+l j ∨ (t.1=i ∧ l j=0 ∧ t.2.val=[1]) := by
  classical
  by_cases f : h t.1 < h i+l j
  · exact Or.inl f
  right
  let x := (change X A).compare (node G (i,j))
  let y := single i (entry Y j)
  have ht : t ∈ (pack (x-y+y)).support := by rw [sub_add_cancel];exact e
  rcases Finset.mem_union.mp (pin_union _ _ ht) with v|v
  · have hs := pin_drop (compare_lead X A i j) v
    omega
  have hg : h t.1 = h i := by
    have q : t.1=i := by
      by_contra hn
      have hs : y ∈ full (fun a => a.1=i) := by
        unfold y
        generalize entry Y j = z
        induction z using normal_induction with
        | zero => simp
        | neg _ ih => rw [single_neg];exact AddSubgroup.neg_mem _ ih
        | add _ _ ih ik => rw [single_add];exact AddSubgroup.add_mem _ ih ik
        | init _ _ => exact full_single (fun _ => rfl)
      exact hn (full_mem hs v)
    rw [q]
  have h₀ : l j=0 := by omega
  have h₁ : y = single i (simplex [(1:G)]) := by
    unfold y;rw [recipe,ite_eq_left h₀]
    rfl
  rw [h₁] at v
  exact ⟨(pin_single v).1,h₀,(pin_single v).2⟩

end Rule
end HaefligerThurston.Fourier.Tower.Age
