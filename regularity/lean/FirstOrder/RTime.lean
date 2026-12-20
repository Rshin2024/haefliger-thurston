import FirstOrder.GStage
import FirstOrder.RVal

/-! Reading the time boundary in the two tags of a horizontal key. -/
noncomputable section
namespace HTFirst.R
open FiniteOrderTools FiniteOrderTools.Paths FiniteOrderTools.Paths.Pos
open scoped Classical

variable {n p : ℕ} {I : Type}

/-- A generated row at stage i is concentrated at i. -/
private lemma time_pair {i r : ℕ} {v : Time.A n I}
    (hv : Generated ((Time.stage n I p).item i r) v) :
    v = Time.V i (v i).1 + Time.H i (v i).2 := by
  have e : (Time.stage n I p).part i v = v := by
    obtain ⟨_, ht⟩ := hv
    induction ht with
    | zero => rw [map_zero]
    | single t => rw [(Time.stage n I p).exactPart i r _ t i, ite_eq_left rfl]
    | neg _ ih => rw [map_neg, ih]
    | add _ _ ih ik => rw [map_add, ih, ik]
    | enlarge _ _ ih => exact ih
  change Time.part n I i v = v at e
  apply e.symm.trans
  change Finsupp.single i (v i) =
    Finsupp.single i ((v i).1, 0) + Finsupp.single i (0, (v i).2)
  rw [← Finsupp.single_add]
  simp

/-- Only the end at i+1 can arrive from a different level. -/
private lemma jump_pair {i r : ℕ} {v : Time.A n I}
    (hv : Generated ((Time.stage n I p).item i r) v) (k : ℕ) :
    (Time.stage n I p).jump k v k =
      (if i = k then ((X n I).d (v i).1 + (v i).2, -(X n I).d (v i).2) else 0) -
      (if i+1 = k then ((v i).2, 0) else 0) := by
  rw [Stage.jump_val]
  change Time.part n I k (Time.d n I v) k = _
  rw [Time.part_apply, Finsupp.single_eq_same]
  conv_lhs => rw [time_pair hv]
  rw [map_add, Time.d_V, Time.d_H]
  simp only [Finsupp.add_apply, Finsupp.sub_apply, Time.V_apply, Time.H_apply]
  split_ifs <;> apply Prod.ext <;> simp

variable {y : Fam (X n I).A} {R D : ℕ} {M : ℕ → ℕ}

private lemma delta_pair (h : (Time.stage n I p).Mixed (p+1) R D M y)
    (k : ℕ) (l : List Addr) :
    (Time.stage n I p).delta Addr y k l k =
      ((X n I).d (y k l k).1 + (y k l k).2, -(X n I).d (y k l k).2) -
      (if k = 0 then 0 else ((y (k-1) l (k-1)).2, 0)) := by
  rw [Stage.delta_at, Stage.raw_eval, Finsupp.finsetSum_apply]
  have hit : k ∈ window (Time.stage n I p).reach k := in_window.mpr (Near.self _ _)
  simp only [jump_pair (h.row _ l), Finset.sum_sub_distrib, Finset.sum_ite_eq', ite_eq_left hit]
  cases k with
  | zero => simp
  | succ k =>
    have hb : k ∈ window (Time.stage n I p).reach (k+1) := by
      rw [in_window, Near]
      change k+1 ≤ k+1 ∧ k ≤ k+1+1
      omega
    simp [Finset.sum_ite_eq', hb]

private lemma signed_pow {G : Type} [AddCommGroup G] (j : ℕ) (z : G) :
    Refinement.sign G j z = (-1:ℤ)^j • z := by
  induction j with
  | zero => simp
  | succ j ih => rw [Refinement.sign_succ, ih, pow_succ, mul_smul]; simp

private lemma orient_at {G : Type} [AddCommGroup G]
    (z : Pos.Row Addr G) (l : List Addr) :
    Stage.orient Addr G z l = (-1:ℤ)^(l.length+1) • z l := by
  induction z using Finsupp.induction with
  | zero => simp
  | single_add k a u _ _ ih =>
    rw [map_add, Finsupp.add_apply, Stage.orient_one, signed_pow, Finsupp.smul_apply,
      ih, Finsupp.add_apply, smul_add]
    by_cases e : l = k
    · subst k; rfl
    rw [Finsupp.single_eq_of_ne e, smul_zero, smul_zero]

private lemma boundary_empty (h : (Time.stage n I p).Mixed (p+1) R D M y) (i : ℕ) :
    (Time.stage n I p).boundary y i [] = 0 := by
  rw [Stage.boundary, Pi.sub_apply, Finsupp.sub_apply, Stage.place, Finsupp.single_eq_same,
    Stage.total_eval, Pi.add_apply, Finsupp.add_apply, Stage.turn_eval, orient_at,
    Stage.delta_at, show (fun k => y k []) = 0 from funext h.nonempty, map_zero]
  simp [Stage.erase]

private lemma boundary_pair (h : (Time.stage n I p).Mixed (p+1) R D M y)
    (i : ℕ) (l : List Addr) (hl : l ≠ []) :
    (Time.stage n I p).boundary y i l i =
      (pos Addr (Time.A n I) (y i)) l i +
      (-1 : ℤ)^(l.length-1) •
        (((X n I).d (y i l i).1 + (y i l i).2, -(X n I).d (y i l i).2) -
          if i = 0 then 0 else ((y (i-1) l (i-1)).2, 0)) := by
  have ep : (-1 : ℤ)^(l.length+1) = (-1 : ℤ)^(l.length-1) := by
    have ht := List.length_pos_of_ne_nil hl
    rw [show l.length+1 = l.length-1+2 by omega, pow_add, neg_one_sq, mul_one]
  rw [Stage.boundary, Pi.sub_apply, Finsupp.sub_apply, Stage.place, Finsupp.single_eq_of_ne hl,
    sub_zero, Stage.total_eval, Pi.add_apply, Finsupp.add_apply, Stage.faces_eval,
    Stage.turn_eval, orient_at, Finsupp.add_apply, Finsupp.smul_apply, delta_pair h, ep]

/-- The two tags read the horizontal and signed vertical parts of the total boundary. -/
theorem stage_entry (h : (Time.stage n I p).Mixed (p+1) R D M y) (a : Key) :
    entry ((Time.stage n I p).boundary y) a =
      pVal y a + tVal y a + (-1:ℤ)^a.deg • (X n I).d (entry y a) := by
  rcases a with ⟨i,l,t⟩
  by_cases hl : l = []
  · subst l
    cases t <;> simp [pVal, tVal, entry, readPair, h.nonempty, boundary_empty h]
  rw [entry, boundary_pair h i l hl]
  cases t <;> by_cases hi : i = 0 <;>
    simp [entry, pVal, tVal, Key.deg, readPair, hl, hi, pow_succ,
      smul_add, smul_sub] <;> abel

/-- The seed has just the level-zero vertex at the reserved address. -/
theorem seed_entry (z : (X n I).A) (a : Key) :
    entry (Stage.seed (Time.V 0 z)) a = if a = origin then z else 0 := by
  rcases a with ⟨i,l,t⟩
  by_cases hl : l = [(0,0)]
  · subst l
    cases i <;> cases t <;>
      simp [entry, readPair, Stage.seed, Stage.place, Stage.initial, Time.V_apply, origin]
  have ho : (⟨i,l,t⟩ : Key) ≠ origin := fun e => hl (congrArg Key.l e)
  rw [ite_eq_right ho]
  cases t <;> simp [entry, readPair, Stage.seed, Stage.place, Finsupp.single_eq_of_ne hl]

end HTFirst.R
