import Range.AAddress
import Mathlib.Data.Nat.ModEq

/-! Prefixes, truncated endpoint distances and finite Boolean tests. -/
namespace HTRange.A

variable {p B k j : ℕ} {a b : Addr p}

lemma Res.mono (h : Res B k a b) (hj : j ≤ k) : Res B j a b :=
  fun i => Nat.ModEq.of_dvd (pow_dvd_pow B hj) (h i)

lemma Prefix.mono (h : Prefix B k a b) (hj : j ≤ k) : Prefix B j a b :=
  ⟨h.1.mono hj, fun t ht => h.2 t (lt_of_lt_of_le ht hj)⟩

lemma Near.mono (h : Near B k a b) (hB : 4 ≤ B) (hj : j ≤ k) : Near B j a b := by
  rcases h with he | ⟨ha,hb,hr,hl,hu⟩
  · exact .inl he
  have hpow : B^j ≤ B^k := Nat.pow_le_pow_right (by omega) hj
  refine .inr ⟨hj.trans_lt ha,hj.trans_lt hb,hr.mono hj,?_,?_⟩
  · intro i
    have := hl i
    omega
  · intro i
    have := hu i
    omega

private lemma clipped_lt {x y N c : ℕ} (hc : 0 < c)
    (h : min x N = min y N) : c*x < N ↔ c*y < N := by
  by_cases he : x = y
  · rw [he]
  have hx := Nat.le_mul_of_pos_left x hc
  have hy := Nat.le_mul_of_pos_left y hc
  omega

lemma Near.status_eq (h : Near B k a b) (hB : 4 ≤ B) :
    status B k a = status B k b := by
  rcases h with he | ⟨_,_,_,hl,hu⟩
  · rw [he]
  funext i
  have hpos : 0 < 4*B := by omega
  simp only [status,tag,clipped_lt hpos (hl i),clipped_lt hpos (hu i)]

lemma near_prefix (hB : 4 ≤ B) (_ha : Legal B a) (_hb : Legal B b)
    (h : Near B k a b) : Prefix B k a b ∧ status B k a = status B k b := by
  refine ⟨⟨?_,fun t ht => (h.mono hB ht.le).status_eq hB⟩,h.status_eq hB⟩
  rcases h with he | ⟨_,_,hr,_⟩
  · subst b
    exact fun _ => rfl
  exact hr

theorem near_admissible {S : Set (Addr p)} (hB : 4 ≤ B) (hs : Admissible B S) :
    ∃ k, ∀ a b : Addr p, Legal B a → Legal B b → Near B k a b → (a ∈ S ↔ b ∈ S) := by
  have hp : 1 < B := by omega
  induction hs with
  | all => exact ⟨0,fun _ _ _ _ _ => iff_of_true trivial trivial⟩
  | depth l =>
    refine ⟨l,?_⟩
    intro a b _ _ h
    rcases h with rfl | ⟨ha,hb,_⟩
    · exact Iff.rfl
    change a.1 = l ↔ b.1 = l
    omega
  | low i x =>
    refine ⟨x,?_⟩
    intro a b _ _ h
    rcases h with rfl | ⟨_,_,_,hl,_⟩
    · exact Iff.rfl
    change a.2 i = x ↔ b.2 i = x
    have he := hl i
    have hx : x < B^x := Nat.lt_pow_self hp
    omega
  | high i x =>
    refine ⟨x,?_⟩
    intro a b _ _ h
    rcases h with rfl | ⟨_,_,_,_,hu⟩
    · exact Iff.rfl
    change B^a.1 - a.2 i = x ↔ B^b.1 - b.2 i = x
    have he := hu i
    have hx : x < B^x := Nat.lt_pow_self hp
    omega
  | res i l x =>
    refine ⟨l,?_⟩
    intro a b _ _ h
    rcases h with rfl | ⟨_,_,hr,_⟩
    · exact Iff.rfl
    change a.2 i % B^l = x ↔ b.2 i % B^l = x
    rw [hr i]
  | compl _ ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨l,fun a b ha hb h => not_congr (hl a b ha hb h)⟩
  | inter _ _ ih it =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨m,hm⟩ := it
    exact ⟨max l m,fun a b ha hb h => and_congr
      (hl a b ha hb (h.mono hB (le_max_left _ _)))
      (hm a b ha hb (h.mono hB (le_max_right _ _)))⟩
  | union _ _ ih it =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨m,hm⟩ := it
    exact ⟨max l m,fun a b ha hb h => or_congr
      (hl a b ha hb (h.mono hB (le_max_left _ _)))
      (hm a b ha hb (h.mono hB (le_max_right _ _)))⟩
  | congr _ he ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨l,fun a b ha hb h => (he a ha).symm.trans ((hl a b ha hb h).trans (he b hb))⟩

end HTRange.A
