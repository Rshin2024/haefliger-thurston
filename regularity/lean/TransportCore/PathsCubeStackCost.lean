import TransportCore.PathsCubeTupleCost

/-!
# The layered filling has bounded incidence

All heights are counted simultaneously. Top copies at different
heights have disjoint tags. The side prisms can share a target,
but the number of surviving copies there is the net jump.
-/

noncomputable section
namespace FiniteOrderTools.Paths.Cube
open Refinement Refinement.Tuples
open Finsupp (single)
open scoped Classical

variable {n d M B D : ℕ} {u : Grid n ℤ}

lemma cells_sum (e : u ∈ Box n d M ℤ) :
    ∑ c ∈ cells n M, single c (u c) = u := by
  have s : u.support ⊆ cells n M := fun c hc => mem_cells (e c hc).2
  refine Eq.trans (Finset.sum_subset (f:=fun c => single c (u c)) s ?_).symm
    (Finsupp.sum_single u)
  intro c _ hc;rw [Finsupp.notMem_support_iff.mp hc,Finsupp.single_zero]

def topBill (u : Grid n ℤ) (c : Cell n) (t : ℤ) : Budget (Node Label) :=
  (layer t u c).natAbs • (topFactor n • ticket (capAt t c))

def sideBill (u : Grid n ℤ) (c : Cell n) (t : ℤ) : Budget (Node Label) :=
  (diff 0 n (layer t u) c).natAbs • (sideFactor n • ticket (sideAt c))

lemma cap_cost (e : u ∈ Box n n M ℤ) (a : 0 < n) (t : ℤ) :
    ListCost (Arity (n+1))
      (∑ c ∈ cells n M, (topBill u c t+sideBill u c t)) (cap center (tag t) (layer t u)) := by
  have b : layer t u ∈ Box n n M ℤ := range_box e _ _
  have g := box_diff b
  change ListCost _ _ (draw _ _ (layer t u) + side t n (diff 0 n (layer t u)))
  have l := congrArg (draw (vertex (tag t)) n) (cells_sum b)
  have r := congrArg (side t n) (cells_sum g)
  rw [map_sum] at l
  rw [map_sum] at r
  rw [← l,← r,← Finset.sum_add_distrib]
  apply Paid.sum
  intro c _
  exact (top_single t c _ (fun x => (b c (Finsupp.mem_support_iff.mpr x)).1)).add
    (side_single t c _ (fun x => by
      rw [(g c (Finsupp.mem_support_iff.mpr x)).1,Nat.sub_add_cancel a]))

lemma top_width (B : ℕ) (u : Grid n ℤ) (c : Cell n) :
    ∑ t ∈ heights B, topBill u c t none ≤ 2*B*topFactor n := by
  calc
    _ ≤ ∑ _ ∈ heights B, topFactor n := by
      apply Finset.sum_le_sum
      intro t _
      simp only [topBill,Pi.smul_apply,smul_eq_mul,ticket_width,mul_one]
      exact mul_le_of_le_one_left (Nat.zero_le _) (layer_small t u c)
    _ = _ := by rw [Finset.sum_const,smul_eq_mul,heights_card]

lemma top_at (t : ℤ) (u : Grid n ℤ) (c : Cell n) (v : Node Label) :
    topBill u c t (some v) ≤ if v.2=tag t then topFactor n else 0 := by
  simp only [topBill,Pi.smul_apply,smul_eq_mul,ticket_fee]
  by_cases e : capAt t c v
  · rw [ite_eq_left e,ite_eq_left e.2,mul_one];exact mul_le_of_le_one_left (Nat.zero_le _) (layer_small t u c)
  rw [ite_eq_right e,mul_zero,mul_zero];exact Nat.zero_le _

lemma top_local (B : ℕ) (u : Grid n ℤ) (c : Cell n) (v : Node Label) :
    ∑ t ∈ heights B, topBill u c t (some v) ≤ topFactor n := by
  refine (Finset.sum_le_sum (s:=heights B) (fun t _ => top_at t u c v)).trans ?_
  by_cases w : ∃ t ∈ heights B, v.2 = tag t
  · obtain ⟨t,ht,e⟩ := w
    rw [Finset.sum_eq_single_of_mem t ht]
    · rw [ite_eq_left e]
    · intro i _ ne
      exact ite_eq_right (fun q => ne (Option.some.inj (Sum.inr.inj (q.symm.trans e))))
  apply le_trans (Finset.sum_eq_zero (fun t ht =>
    ite_eq_right (fun eq => w ⟨t,ht,eq⟩))).le
  exact Nat.zero_le _

lemma side_bill_sum (e : u ∈ Box n n M ℤ) (h : ∀ c, (u c).natAbs ≤ B) (c : Cell n)
    (q : Option (Node Label)) :
    ∑ t ∈ heights B, sideBill u c t q =
      (diff 0 n u c).natAbs * (sideFactor n * ticket (sideAt c) q) := by
  simp only [sideBill,Pi.smul_apply,smul_eq_mul,← Finset.sum_mul,jumps e h]

lemma side_max (e : u ∈ Box n n M ℤ) (h : ∀ c, (u c).natAbs ≤ B)
    (r : ∀ c, (diff 0 n u c).natAbs ≤ D) (c : Cell n) (q : Option (Node Label)) :
    ∑ t ∈ heights B, sideBill u c t q ≤ D * sideFactor n := by
  rw [side_bill_sum e h]
  apply Nat.mul_le_mul (r _)
  apply mul_le_of_le_one_right (Nat.zero_le _)
  have b := ticket_bounded (sideAt c) q
  cases q <;> exact b

lemma no_charge (u : Grid n ℤ) (c : Cell n) (t : ℤ) (v : Node Label)
    (e : ¬ sideAt c v) : (topBill u c t + sideBill u c t) (some v) = 0 := by
  have ne : ¬ capAt t c v := fun h => e ⟨h.1,some t,h.2⟩
  simp only [topBill,sideBill,Pi.add_apply,Pi.smul_apply,ticket_fee,ite_eq_right e,
    ite_eq_right ne,smul_zero,add_zero]

def stackW (n M B D : ℕ) := (2*(M+1))^n * (2*B*topFactor n+D*sideFactor n)
def stackD (n D : ℕ) := 3^n * (topFactor n+D*sideFactor n)
def stackBudget (n M B D : ℕ) : Budget (Node Label)
  | none => stackW n M B D
  | some v => if Fresh v then stackD n D else 0

end FiniteOrderTools.Paths.Cube
