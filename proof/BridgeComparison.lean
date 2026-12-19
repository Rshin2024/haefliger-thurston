import BridgeConeEntry

/-! The comparison is a chain map and preserves the augmentation. -/
noncomputable section
namespace HaefligerThurston.Wall.Tuples.Bridge
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tensor
variable {G I J : Type} [Monoid G] {h : I → ℕ} {l : J → ℕ}
    {p q n m k r : ℕ} {X : Matrix (shape G) h} {Y : Matrix (shape G) l}
    {x : Col I G} {y : Col J G}

variable (a : Mark X)

lemma ψ_base : ψ X a.base = 1 := by
  change ψ X (node G _) = _
  rw [ψ_node,recipe,ite_eq_left a.low0]

lemma ψ_eps (x : Col I G) : eps G (ψ X x) = a.eps x := by
  induction x using Finsupp.induction with
  | zero => simp
  | single_add i v z _ _ ih =>
    rw [map_add,map_add,map_add,ih]
    congr 1
    change (ringData G).e (read (entry X) (single i v)) = (ringData G).e (single i v a.at0)
    rw [read_single,map_mul]
    by_cases u : a.at0 = i
    · subst i;rw [single_eq_same,recipe,ite_eq_left a.low0,map_one,one_mul]
    · have t : 0 < h i := Nat.pos_of_ne_zero (fun e => u ((a.unique i).mp e).symm)
      have e : (ringData G).e (entry X i) = 0 := level_eps (entry_gr X i) t
      rw [e,zero_mul,single_eq_of_ne u,map_zero]

include a in
theorem entry_chain (i : I) : d G (entry X i) = ψ X (X.row i) := by
  suffices t : ∀ n, ∀ i, h i < n → d G (entry X i) = ψ X (X.row i) from
    t (h i+1) i (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro i e;omega
  | succ n ih =>
    intro i e
    rw [recipe]
    split
    · rename_i k
      rw [zero_row X k,map_zero]
      exact (ringData G).d_one
    · have t : d G (ψ X (X.row i)) = 0 := by
        have f : d G (ψ X (X.row i)) = ψ X (X.d (X.row i)) :=
          read_chain X (entry_gr X) ih (low_mono (Nat.le_of_lt_succ e) (X.small i))
        rw [f,show X.d (X.row i)=0 from X.flat i,map_zero]
      have g := cone_one (ψ X (X.row i))
      rwa [t,map_zero,add_zero,ψ_eps a,a.reduced.mp (a.cycles i),zero_smul,sub_zero] at g

include a in
lemma ψ_chain (x : Col I G) : d G (ψ X x) = ψ X (X.d x) := by
  obtain ⟨r,k⟩ := finite_depth h x
  exact read_chain X (entry_gr X) (fun i _ => entry_chain a i) k

end HaefligerThurston.Wall.Tuples.Bridge
