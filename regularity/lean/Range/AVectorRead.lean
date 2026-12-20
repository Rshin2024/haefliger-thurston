import Range.AVectorCoord
import Range.AVectorWeight
import Range.ARaw
import Range.ACollarBasic

/-! Read the p rows at one depth. Give each row d private coordinates
and encode the remaining entries together in one common coordinate. -/
noncomputable section
namespace HTRange.A.DigitVector
open FiniteTransport

variable {p n d B L J : ℕ}

def readings (P : Path d B L J) (j : ℕ) (a : Addr p) (i : Fin p) :=
  read P a.1 j (a.2 i)

def values (J : ℕ) (v : Fin p → (Fin d → ℝ) × ℝ) : Slot p d → ℝ :=
  Sum.elim (fun e => (v e.1).1 e.2) (fun _ => weighted J (fun i => (v i).2))

def value (s : Params p n d B L J) (P : Path d B L J) (j : ℕ) (a : Addr p) : E n :=
  pack s (values J (readings P j a))

def cost (p : ℕ) (P : Path d B L J) : ℝ := ((p : ℝ) * d + p) * stepCost P

variable (s : Params p n d B L J) (P : Path d B L J)

lemma private_value (j : ℕ) (a : Addr p) (i : Fin p) (l : Fin d) :
    value s P j a (axes s (.inl (i,l))) = (read P a.1 j (a.2 i)).1 l := by
  rw [value, pack_apply]
  rfl

lemma common_value (j : ℕ) (a : Addr p) :
    value s P j a (axes s (.inr ())) = weighted J (fun i => (read P a.1 j (a.2 i)).2) := by
  rw [value, pack_apply]
  rfl

lemma value_bound (j : ℕ) (a : Addr p) (hj : j ≤ a.1) : ‖value s P j a‖ ≤ s.C := by
  have hB := s.hB
  have hp (i : Fin p) (l : Fin d) :
      |values J (readings P j a) (.inl (i,l))| ≤ 10 :=
    read_private_bound P (by omega) hj (a.2 i) l
  have hs : |values J (readings P j a) (.inr ())| ≤ (p : ℝ) * 2 := by
    change |weighted J (fun i => (read P a.1 j (a.2 i)).2)| ≤ _
    apply weighted_bound s
    intro i
    have h := read_shared_bound P a.1 j (a.2 i)
    exact (abs_of_nonneg h.1).le.trans h.2
  apply (pack_bound s hp hs).trans
  have hn : (p:ℝ) * d < n := by exact_mod_cast s.hn
  linarith only [hn, s.bound, Nat.cast_nonneg (α:=ℝ) p, Nat.cast_nonneg (α:=ℝ) n]

lemma value_depth (j : ℕ) (a : Addr p) :
    value s P (j+1) (up B a) = value s P j a := by
  have hB : 0 < B := lt_of_lt_of_le (by decide : 0 < 4) s.hB
  have h : readings P (j+1) (up B a) = readings P j a :=
    funext fun i => read_depth P hB a.1 j (a.2 i)
  rw [value, value, h]

lemma value_depth_zero (a : Addr p) :
    value s P 0 (up B a) = value s P 0 a := by
  have hB : 0 < B := lt_of_lt_of_le (by decide : 0 < 4) s.hB
  have h : readings P 0 (up B a) = readings P 0 a :=
    funext fun i => read_depth_zero P hB a.1 (a.2 i)
  rw [value, value, h]

lemma value_step (j : ℕ) (a : Addr p) (i : Fin p) (h : Legal B (inc a i)) :
    dist (value s P j (inc a i)) (value s P j a) ≤ cost p P / (B:ℝ)^j := by
  have hB : 0 < B := lt_of_lt_of_le (by decide : 0 < 4) s.hB
  have hx : a.2 i + 1 ≤ B^a.1 := by simpa only [inc, Function.update_self] using h i
  let R := stepCost P / (B:ℝ)^j
  have hR : 0 ≤ R := div_nonneg (stepCost_pos P hB).le (by positivity)
  have hstep (l : Fin p) :
      (∀ q, |(readings P j (inc a i) l).1 q - (readings P j a l).1 q| ≤ R) ∧
      |(readings P j (inc a i) l).2 - (readings P j a l).2| ≤ R := by
    by_cases hl : l = i
    · subst l
      simpa only [readings, inc, Function.update_self] using read_step P hB a.1 j (a.2 i) hx
    · have he : readings P j (inc a i) l = readings P j a l := by
        simp only [readings, inc, Function.update_of_ne hl]
      rw [he]
      exact ⟨fun _ => by rw [sub_self, abs_zero]; exact hR,
        by rw [sub_self, abs_zero]; exact hR⟩
  have hs : |weighted J (fun l => (readings P j (inc a i) l).2) -
      weighted J (fun l => (readings P j a l).2)| ≤ (p:ℝ) * R := by
    rw [weighted_sub]
    exact weighted_bound s (fun l => (hstep l).2)
  unfold value
  apply (pack_distance s (u := R) (w := (p:ℝ) * R)
    (fun l q => (hstep l).1 q) hs).trans
  unfold cost R
  exact le_of_eq (by ring)

lemma value_same (j : ℕ) (a b : Addr p) (ha : Legal B a) (hb : Legal B b)
    (hj : j ≤ a.1) (hj' : j ≤ b.1) (hr : Res B j a b)
    (ht : status B j a = status B j b) : value s P j a = value s P j b := by
  have hB : 2 ≤ B := le_trans (by decide : 2 ≤ 4) s.hB
  have h : readings P j a = readings P j b :=
    funext fun i => read_eq P hB (ha i) (hb i) hj hj' (hr i) (congrFun ht i)
  rw [value, value, h]

lemma value_common (j : ℕ) (a b : Addr p) (hr : Res B j a b) :
    value s P j a (axes s (.inr ())) = value s P j b (axes s (.inr ())) := by
  rw [common_value, common_value]
  exact congrArg (weighted J) (funext fun i => read_shared_eq P a.1 b.1 (hr i))

end HTRange.A.DigitVector
