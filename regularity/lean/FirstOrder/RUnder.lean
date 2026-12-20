import FirstOrder.RDel

/-! Degree and containment properties for the positional and time boundary. -/
namespace HTFirst.R
open Finsupp

namespace Key
variable {a b c : Key}

theorem under_trans (h : a.under b) (k : b.under c) : a.under c := by
  obtain ⟨_, hsub, htag⟩ := h
  obtain ⟨hc, ksub, ktag⟩ := k
  refine ⟨hc, ksub.trans hsub, ?_⟩
  rcases htag with ⟨hi, hh⟩ | ⟨ha, hb, hi⟩
  · simpa only [hi, hh] using ktag
  · rcases ktag with ⟨ki, kh⟩ | ⟨hb', _, _⟩
    · exact Or.inr ⟨ha, kh.symm.trans hb, by rwa [← ki]⟩
    · simp [hb] at hb'

private lemma of_hor_ne (h : a.hor b ≠ 0) :
    ∃ m, del a.l m ≠ 0 ∧ loc a.i a.h m = b := by
  have hb := Finsupp.mem_support_iff.mpr h
  rw [hor, support_embDomain] at hb
  obtain ⟨m, hm, hmb⟩ := Finset.mem_map.mp hb
  exact ⟨m, Finsupp.mem_support_iff.mp hm, hmb⟩

private lemma tim_step (h : a.tim b ≠ 0) : a.deg = b.deg + 1 ∧ a.under b := by
  rw [tim] at h
  split at h
  · rename_i ht
    have he : (⟨a.i, a.l, false⟩ : Key) = b ∨ (⟨a.i + 1, a.l, false⟩ : Key) = b := by
      by_contra! hne
      exact h (by rw [smul_apply, sub_apply, single_eq_of_ne' hne.1, single_eq_of_ne' hne.2,
        sub_zero, smul_zero])
    rcases he with rfl | rfl <;> simp [deg, under, ht.1, ht.2]
  · simp at h

private lemma tim_bound (a b : Key) : (a.tim b).natAbs ≤ 2 := by
  rw [tim]
  split
  · rw [smul_apply, sub_apply, smul_eq_mul, Int.natAbs_mul, Int.natAbs_pow,
      single_apply, single_apply]
    split_ifs <;> simp
  · simp

private lemma bd_step (h : a.bd b ≠ 0) : a.deg = b.deg + 1 ∧ a.under b := by
  by_cases hh : a.hor b = 0
  · exact tim_step (by simpa [bd, hh] using h)
  obtain ⟨m, hm, rfl⟩ := of_hor_ne hh
  obtain ⟨hne, hsub, hlen⟩ := del_spec hm
  refine ⟨?_, hne, hsub, Or.inl ⟨rfl, rfl⟩⟩
  change a.l.length - 1 + a.h.toNat = m.length - 1 + a.h.toNat + 1
  have hpos : 0 < m.length := List.length_pos_iff.mpr hne
  omega

/-- Every nonzero incidence goes down one horizontal degree. -/
theorem bd_degree (h : a.bd b ≠ 0) : a.deg = b.deg + 1 :=
  (bd_step h).1

/-- All nonzero faces belong to the finite sublist and time closure. -/
theorem bd_under (h : a.bd b ≠ 0) : a.under b :=
  (bd_step h).2

/-- The total multiplicity at a target is bounded even for repeated addresses. -/
theorem bd_bound (a b : Key) : (a.bd b).natAbs ≤ a.l.length + 2 := by
  rw [bd, add_apply]
  apply (Int.natAbs_add_le _ _).trans
  refine Nat.add_le_add ?_ (tim_bound a b)
  by_cases hh : a.hor b = 0
  · simp [hh]
  obtain ⟨m, _, rfl⟩ := of_hor_ne hh
  rw [hor, embDomain_apply_self]
  exact del_bound a.l m

end Key
end HTFirst.R
