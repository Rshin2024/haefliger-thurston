import Range.SRaw
import Range.TJoin

/-! # Counting one possible coarse origin of a given tagged facet word -/
noncomputable section
namespace HTRange.S

open scoped Classical
variable {p B k : ℕ}

/-- The complete ordered word is fixed, including its time tags. -/
def Hit (B : ℕ) (U : Fin (k+2) → Addr p) (i : Fin (k+2))
    (V : Fin (k+1) → Addr p) (a : Addr p) : Prop :=
  (fun j => join B a (U (i.succAbove j))) = V

variable {U : Fin (k+2) → Addr p} {V : Fin (k+1) → Addr p} {i : Fin (k+2)}
    {a b : Addr p}

theorem Hit.unique (hB : 0 < B) (ha : Hit B U i V a) (hb : Hit B U i V b) : a = b :=
  join_right_cancel hB (U (i.succAbove 0)) (congrFun (ha.trans hb.symm) 0)

theorem Hit.early (ha : Hit B U i V a) : a.1 < (V 0).1 + 1 := by
  have h : join B a (U (i.succAbove 0)) = V 0 := congrFun ha 0
  rw [← h]
  exact Nat.lt_succ_of_le (Nat.le_add_right _ _)

theorem Hit.interior (ha : Hit B U i V a) (hl : Legal B a)
    (hv : ∀ j, Legal B (join B a (U j))) (ht : ¬ Outside B (List.ofFn V)) :
    InteriorAddr B a := by
  intro l
  refine (hl l).lt_of_ne ?_
  intro he
  apply ht
  refine ⟨l,1,le_rfl,?_⟩
  intro v hm
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hm
  have h : join B a (U (i.succAbove j)) = V j := congrFun ha j
  rw [← h, one_mul]
  refine (hv _ l).antisymm ?_
  simp only [join,he,pow_add]
  rw [Nat.mul_comm (B^a.1)]
  exact Nat.le_add_right _ _


theorem join_legal_inside (ha : InteriorAddr B a) (hb : Legal B b) :
    Legal B (join B a b) := by
  intro l
  simp only [join,pow_add]
  calc
    _ ≤ B^b.1 * a.2 l + B^b.1 := Nat.add_le_add_left (hb l) _
    _ = B^b.1 * (a.2 l+1) := (Nat.mul_succ _ _).symm
    _ ≤ B^b.1 * B^a.1 := Nat.mul_le_mul_left _ (ha l)
    _ = B^a.1 * B^b.1 := Nat.mul_comm _ _

theorem hit_iff (hU : ∀ j, Legal B (U j)) (i : Fin (k+2))
    (ht : ¬ Outside B (List.ofFn V)) :
    (∃ a : Addr p, a.1 < (V 0).1+1 ∧ InteriorAddr B a ∧ Hit B U i V a) ↔
    (∃ a : Addr p, (Legal B a ∧ ∀ j, Legal B (join B a (U j))) ∧ Hit B U i V a) := by
  constructor
  · rintro ⟨a,_,ha,he⟩
    exact ⟨a,⟨fun l => (ha l).le,fun j => join_legal_inside ha (hU j)⟩,he⟩
  · rintro ⟨a,⟨ha,hv⟩,he⟩
    exact ⟨a,he.early,he.interior ha hv ht,he⟩

end HTRange.S

