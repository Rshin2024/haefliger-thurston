import FiniteDirect.SumPacking

/-!
# Comparing the partial products of two tables

The quotient array records the entire correction to the chosen lift.
There is no predecessor slot when the block starts in column zero.
-/

open scoped Classical commutatorElement
namespace FiniteOrderTools.Summation
noncomputable section
variable {G E F : Type} [Group G] [Group E] [Group F]

namespace Table

def diff (w v : Table F) : Grid F := w.u⁻¹ * v.u

/-- Before entering the block the two partial products coincide. -/
lemma incoming {w v : Table F} {s : Start} {d : ℕ} (h : SameOff (Band s d) w.u v.u)
    (i : Row) : colUp w.u i (s i) = colUp v.u i (s i) := by
  cases e : s i with
  | zero => rfl
  | succ j => exact h i j (by unfold Band;omega)

lemma diff_step (w v : Table F) (i : Row) (j : ℕ) :
    w.diff v i j = (w.c i j)⁻¹ * (colUp w.u i j)⁻¹ * colUp v.u i j * v.c i j := by
  have r (t : Table F) : t.u i j = colUp t.u i j * t.c i j :=
    (congrFun (congrFun t.recurrence i) j).symm
  change (w.u i j)⁻¹ * v.u i j = _
  rw [r w, r v, mul_inv_rev, ← mul_assoc]

lemma diff_pick_zero {w v : Table F} {s : Start} {d : ℕ}
    (h : SameOff (Band s d) w.u v.u) :
    pick s 0 (w.diff v) = (pick s 0 w.c)⁻¹ * pick s 0 v.c := by
  funext i j
  by_cases e : j = s i
  · simp [pick, e, diff_step, incoming h i, mul_assoc]
  · simp [pick, e]

lemma diff_pick_succ (w v : Table F) (s : Start) (k : ℕ) :
    pick s (k+1) (w.diff v) =
      (pick s (k+1) w.c)⁻¹ * pick s k (w.diff v) * pick s (k+1) v.c := by
  funext i j
  by_cases e : j = s i
  · subst j
    simp only [pick,ite_true,Pi.mul_apply,Pi.inv_apply]
    rw [diff_step w v i (s i + (k+1))]
    change _ = _ * ((w.u i (s i+k))⁻¹ * v.u i (s i+k)) * _
    rw [← mul_assoc]
    rfl
  · simp [pick,e]

lemma mask_diff {w v : Table F} {m : Cut} (h : SameOff m w.u v.u) :
    mask m (w.diff v) = w.diff v := by
  funext i j
  by_cases e : m i j
  · simp [mask,e]
  · simp [mask,e,diff,h i j e]

lemma SameOff_c {w v : Table F} {m : Cut} (ha : SameOff m w.a v.a)
    (hb : SameOff m w.b v.b) : SameOff m w.c v.c := by
  intro i j e
  rw [c,c,comm_apply,comm_apply, ha i j e,hb i j e]

/-- At the final slot the two partial products already agree.
Look one slot farther and cancel its common commutator on the right. -/
lemma last_pick {w v : Table F} {s : Start} {k : ℕ}
    (hc : SameOff (Band s (k+1)) w.c v.c) (hu : SameOff (Band s (k+1)) w.u v.u) :
    pick s k (w.diff v) = 1 := by
  funext i j
  have hout : ¬ Band s (k+1) i (s i + (k+1)) := fun h => lt_irrefl _ h.2
  have e := hu i _ hout
  have h : w.u i (s i+k) = v.u i (s i+k) := by
    rw [← w.recurrence, ← v.recurrence, Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,Pi.mul_apply,
        hc i _ hout] at e
    exact mul_right_cancel e
  by_cases a : j = s i <;> simp [pick,a,diff,h]

end Table

namespace Packing
variable {C : Central E G} (B : Packing C F)
variable {w v : Table F} {s : Start} {d : ℕ}

lemma diff_mem (hw : B.Good w) (hv : B.Good v) : w.diff v ∈ B.D :=
  B.D.mul_mem (B.D.inv_mem hw.u) hv.u

/-- All column arguments are packed at their starting slots. -/
def cc (w : Table F) (s : Start) (k : ℕ) : E :=
  C.bracket (B.P (pick s k w.a)) (B.P (pick s k w.b))

lemma p_cc (hw : B.Good w) (s : Start) (k : ℕ) :
    C.p (B.cc w s k) = B.P (pick s k w.c) := by
  rw [cc,C.p_bracket,Table.c,pick_comm,B.P_comm (B.get hw.a _ _) (B.get hw.b _ _)]

lemma p_delta (hw : B.Good w) (hv : B.Good v) (h : SameOff (Band s d) w.u v.u) (k : ℕ) :
    C.p (delta (B.cc w s) (B.cc v s) (k+1)) = B.P (pick s k (w.diff v)) := by
  induction k with
  | zero =>
    rw [delta_succ, delta_zero, mul_one, map_mul, map_inv, B.p_cc hw, B.p_cc hv,
      Table.diff_pick_zero h, B.mul (B.D.inv_mem (B.get hw.c _ _)) (B.get hv.c _ _),
      B.inv (B.get hw.c _ _)]
  | succ k ih =>
    rw [delta_succ, map_mul, map_mul, map_inv, ih, B.p_cc hw, B.p_cc hv,
      Table.diff_pick_succ,
      B.mul (B.D.mul_mem (B.D.inv_mem (B.get hw.c _ _)) (B.get (B.diff_mem hw hv) _ _))
        (B.get hv.c _ _),
      B.mul (B.D.inv_mem (B.get hw.c _ _)) (B.get (B.diff_mem hw hv) _ _),
      B.inv (B.get hw.c _ _)]

lemma endpoint_kernel (hw : B.Good w) (hv : B.Good v) (ha : SameOff (Band s d) w.a v.a)
    (hb : SameOff (Band s d) w.b v.b) (hu : SameOff (Band s d) w.u v.u) :
    C.p (delta (B.cc w s) (B.cc v s) d) = 1 := by
  cases d with
  | zero => rw [delta_zero,map_one]
  | succ k =>
    rw [B.p_delta hw hv hu, Table.last_pick (Table.SameOff_c ha hb) hu,B.one]

lemma p_stair {x : Grid F} {f : ℕ → E} (hx : x ∈ B.D)
    (hf : ∀ k, C.p (f k) = B.P (pick s k x)) (n : ℕ) :
    C.p (stair B.T f n) = B.P (mask (Band s n) x) := by
  induction n with
  | zero => rw [band_empty,B.one];exact map_one _
  | succ k ih =>
    rw [stair_succ,map_mul,ih,B.col_back hx (hf k),band_succ,B.mul (B.cut hx _) (B.cut hx _)]

lemma p_change (hw : B.Good w) (hv : B.Good v) (hu : SameOff (Band s d) w.u v.u) (n : ℕ) :
    C.p (changeStair B.T (B.cc w s) (B.cc v s) n) =
    B.P (mask (Band s n) (w.diff v)) :=
  B.p_stair (B.diff_mem hw hv) (B.p_delta hw hv hu) n

lemma change_U (hw : B.Good w) (hv : B.Good v) (hu : SameOff (Band s d) w.u v.u) :
    B.P v.u = B.P w.u * C.p (changeStair B.T (B.cc w s) (B.cc v s) d) := by
  rw [B.p_change hw hv hu,Table.mask_diff hu,Table.diff,
    B.mul (B.D.inv_mem hw.u) hv.u, B.inv hw.u, mul_inv_cancel_left]

lemma cc_shift (hw : B.Good w) (s : Start) (k : ℕ) :
    (B.T^k) (B.cc w s k) = B.piece w (Slot s k) := by
  rw [cc,Central.bracket,map_commutatorElement]
  exact (C.bracket_eq
    (B.col_back hw.a (s := s) (k := k) (C.p_lift _))
    (B.col_back hw.b (s := s) (k := k) (C.p_lift _))).symm

lemma stair_piece (hw : B.Good w) (s : Start) (n : ℕ) :
    stair B.T (B.cc w s) n = B.piece w (Band s n) := by
  induction n with
  | zero => rw [piece,band_empty,band_empty,B.one,C.bracket_one];rfl
  | succ k ih =>
    rw [stair_succ,ih,B.cc_shift hw]
    symm
    rw [piece, band_succ, band_succ, B.mul (B.cut hw.a _) (B.cut hw.a _),
      B.mul (B.cut hw.b _) (B.cut hw.b _)]
    exact B.piece_mul hw (m := Band s k) (n := Slot s k) (fun _ _ h e => h.2.ne e)

/-- The new partial product at position n is shifted to position n+1.
It therefore commutes with the entire new prefix through n. -/
lemma commute_next (hw : B.Good w) (hv : B.Good v) (hu : SameOff (Band s d) w.u v.u) (n : ℕ) :
    Commute ((B.T^(n+1)) (delta (B.cc w s) (B.cc v s) (n+1)))
      (stair B.T (B.cc v s) (n+1)) := by
  rw [pow_succ',B.stair_piece hv]
  have hdiff := B.diff_mem hw hv
  have h := B.col_spec (B.cut hdiff _) (B.col_back hdiff (B.p_delta hw hv hu n))
  rw [col_slot] at h
  exact (B.separated (B.cut hv.c _) (B.cut (B.col hdiff) _)
    (apart_next s (n+1) _ _) (B.p_piece hv _) h).symm

lemma commute_prev (hw : B.Good w) (hv : B.Good v) (hu : SameOff (Band s d) w.u v.u) (n : ℕ) :
    Commute (changeStair B.T (B.cc w s) (B.cc v s) n) ((B.T^n) (B.cc w s n)) := by
  rw [B.cc_shift hw]
  exact B.separated (B.cut (B.diff_mem hw hv) _) (B.cut hw.c _)
    (apart_next s n _ _) (B.p_change hw hv hu n) (B.p_piece hw _)

lemma compare_piece (hw : B.Good w) (hv : B.Good v) (hu : SameOff (Band s d) w.u v.u) :
    B.T (changeStair B.T (B.cc w s) (B.cc v s) d) * B.piece v (Band s d) =
      B.piece w (Band s d) * changeStair B.T (B.cc w s) (B.cc v s) d *
        (B.T^d) (delta (B.cc w s) (B.cc v s) d) := by
  rw [← B.stair_piece hw, ← B.stair_piece hv]
  exact stair_compare _ _ _ _ (fun n _ => B.commute_next hw hv hu n)
    (fun n _ => B.commute_prev hw hv hu n)

end Packing
end
end FiniteOrderTools.Summation
