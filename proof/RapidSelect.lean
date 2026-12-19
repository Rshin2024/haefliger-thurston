import RapidEstimate

/-! A fixed choice on a ball, including the quantifier over every
derivative order. No regularity of the choice operation is used. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Assembly
open HaefligerThurston.Summation
open Filter Metric Real

lemma entry_or_blank {G : Type} [Group G] (w : Word G) (k : ℕ) :
    entry w k ∈ w ∨ entry w k = (1,1) := by
  by_cases h : w.length ≤ k
  · exact .inr (entry_beyond w k h)
  · have e := Nat.lt_of_not_ge h
    exact .inl (by simp [entry,List.getElem?_eq_getElem e])

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {b J : ℕ}

namespace Estimate
variable (P : Estimate E b J)

lemma output {g : Diff E} {t : Diff E × Diff E} (h : t ∈ P.list g) : P.eligible g := by
  by_contra k
  rw [P.empty k] at h
  simp at h

lemma supports (g : Diff E) (k : ℕ) :
    Inside (entry (P.list g) k).1.val P.outer ∧ Inside (entry (P.list g) k).2.val P.outer := by
  rcases entry_or_blank (P.list g) k with he|he
  · obtain ⟨a,z,_⟩ := (P.specification g (P.output he)).2.2 _ he
    exact ⟨a,z⟩
  · rw [he];exact ⟨fun _ _ => rfl,fun _ _ => rfl⟩

lemma cost {g : Diff E} {n : ℕ} (k : ℕ)
    (a : root g P.s ≤ 1) (d : root g P.s ≤ P.cut n)
    (u : gauge g (2*(P.index n+1)) ≤ 1) :
    gauge (entry (P.list g) k).1 n ≤ P.C n * root g P.s ∧
    gauge (entry (P.list g) k).2 n ≤ (P.C n * divider (P.index n)) * root g P.s := by
  have pc := (P.positive.2.2 n).2
  have pd := divider_pos (P.index n)
  have pn := root_nn g P.s
  rcases entry_or_blank (P.list g) k with he|he
  · have h := P.output he
    have e := root_pos h.2.1 P.s
    obtain ⟨hl,hr⟩ := ((P.specification _ h).2.2 _ he).2.2 n d
    have q := gauge_interpolate g (P.index n) e a
      (by rw [root_power];exact gauge_mono g (Nat.zero_le _)) u
    refine ⟨hl,hr.trans ((div_le_iff₀ (by positivity)).mpr ?_)⟩
    apply (mul_le_mul_of_nonneg_left q pc.le).trans
    calc
      _ = P.C n * divider (P.index n) * (root g P.s)^10 := by ring
      _ ≤ P.C n * divider (P.index n) * (root g P.s)^9 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one pn a (by decide)) (by positivity)
      _ = _ := by ring
  · rw [he]
    exact ⟨(gauge_one _).trans_le (by positivity),(gauge_one _).trans_le (by positivity)⟩

lemma series {u : ℕ → Diff E} (h : Sequences u) (k : ℕ) :
    Sequences (fun i => (entry (P.list (u i)) k).1) ∧
    Sequences (fun i => (entry (P.list (u i)) k).2) := by
  have r := root_rapid h P.s
  have e (n : ℕ) : ∀ᶠ i in cofinite, (gauge (entry (P.list (u i)) k).1 n ≤
      P.C n * root (u i) P.s ∧ gauge (entry (P.list (u i)) k).2 n ≤
      (P.C n * divider (P.index n)) * root (u i) P.s) := by
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [rate_eventual r zero_lt_one,
      rate_eventual r (P.positive.2.2 n).1,
      rate_eventual (gauge_sub.mp h.1.1 (2*(P.index n+1))) zero_lt_one] with i a d v
    exact P.cost k a d v
  constructor
  · refine Decays.sequence (gauge_sub.mpr ?_) (fun i => (P.supports (u i) k).1)
    exact fun n => rate_of_eventual (rate_scale (P.positive.2.2 n).2.le r) ((e n).mono (fun _ v => v.1))
  · refine Decays.sequence (gauge_sub.mpr ?_) (fun i => (P.supports (u i) k).2)
    exact fun n => rate_of_eventual
      (rate_scale (mul_nonneg (P.positive.2.2 n).2.le (divider_pos _).le) r) ((e n).mono (fun _ v => v.2))

end Estimate
end HaefligerThurston.Rapid
