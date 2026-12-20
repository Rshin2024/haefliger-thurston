import Range.ALayerCluster
import Range.ANearGrouped

/-! A separated layer at every depth, with exact radii on the isolated head. -/

noncomputable section
namespace HTRange.A
open FiniteTransport LayerCode

variable {p n d B : ℕ} {g : Grid p n d B} {H α C : ℝ} {P : ℕ → Addr p → E n}

private lemma gap_at_centers (h : Separation g H α C P)
    (k : ℕ) (a b : Addr p) (ha : Legal B a) (hb : Legal B b) (hka : k < a.1) (hkb : k < b.1) :
    dist (P k a) (P k b) ≤ dist (g.center a) (g.center b) + 6*C*g.q^(k+1) ∧
    dist (g.center a) (g.center b) ≤ dist (P k a) (P k b) + 6*C*g.q^(k+1) := by
  have ha' := h.near k a ha hka
  have hb' := h.near k b hb hkb
  constructor
  · have h₁ := dist_triangle (P k a) (g.center a) (P k b)
    rw [dist_comm (P k a) (g.center a)] at h₁
    linarith only [h₁,dist_triangle (g.center a) (g.center b) (P k b),ha',hb']
  · have h₂ := dist_triangle (P k a) (P k b) (g.center b)
    rw [dist_comm (P k b) (g.center b)] at h₂
    linarith only [h₂,dist_triangle (g.center a) (P k a) (g.center b),ha',hb']

/-- Pick one legal slot in each cluster of each prefix group. -/
theorem Separation.layer (h : Separation g H α C P) (k : ℕ) : Nonempty (Layer g H k) := by
  obtain ⟨R⟩ := radii h k
  obtain ⟨A⟩ := clusters h R
  let r (a : Addr p) := if a.1 ≤ k then g.rad a else R.size a
  have hH : 1 ≤ H := by
    have h₁ : (1:ℝ) ≤ 16^((3^p)^2 : ℕ) := one_le_pow₀ (by norm_num)
    exact (one_le_mul_of_one_le_of_one_le (by linarith only [h.bound]) h₁).trans h.high
  have hH₀ := zero_le_one.trans hH
  have hq : 0 < g.q^(k+1) := pow_pos g.pos _
  have hcq := mul_le_mul_of_nonneg_right h.bound hq.le
  have anti {i j : ℕ} (hij : i ≤ j) : g.q^(j+1) ≤ g.q^(i+1) :=
    pow_le_pow_of_le_one g.pos.le g.small.le (Nat.succ_le_succ hij)
  have scale (a : Addr p) : g.q^(k+1) ≤ r a := by
    unfold r
    split
    · rename_i hle
      exact anti hle
    · linarith only [R.lo a,hcq,hq]
  have cap (a : Addr p) (s : ℕ) (hs : s ≤ k) (ha : s ≤ a.1) : r a ≤ H * g.q^(s+1) := by
    unfold r
    split
    · exact (anti ha).trans (le_mul_of_one_le_left (pow_pos g.pos _).le hH)
    · exact (R.hi a).trans (mul_le_mul_of_nonneg_left (anti hs) hH₀)
  have grouped (a : Addr p) (ha : Legal B a) : Grouped B k a (A.rep a) :=
    (key_eq h.big ha (A.legal _ (A.mem a ha))).mp (A.close a ha).1
  refine ⟨⟨A.reps,A.rep,r,A.legal,A.mem,A.fixed,?_,fun a _ => scale a,?_,?_,?_,?_⟩⟩
  · intro a ha j hj
    exact near_of_grouped h.big ha (A.legal _ (A.mem a ha)) hj (grouped a ha)
  · intro a ha b hb hne
    have hla := A.legal _ ha
    have hlb := A.legal _ hb
    by_cases hg : Grouped B k a b
    · have eq := (key_eq h.big hla hlb).mpr hg
      rcases hg with heq | ⟨hka,hkb,_⟩
      · exact (hne heq).elim
      have hfar := (R.gap a b hla hlb eq).resolve_left
        (fun he => hne (A.separate a ha b hb ⟨eq,he⟩))
      simp only [r,not_le.mpr hka,not_le.mpr hkb,↓reduceIte,← R.eq a b eq]
      linarith only [hfar,(gap_at_centers h k a b hla hlb hka hkb).1,R.lo a,hcq,hq]
    · let s := min k (min a.1 b.1)
      have hs : s ≤ k := min_le_left _ _
      have hsa : s ≤ a.1 := (min_le_right _ _).trans (min_le_left _ _)
      have hsb : s ≤ b.1 := (min_le_right _ _).trans (min_le_right _ _)
      have hw : 8 * H * g.q^(s+1) < dist (g.center a) (g.center b) := by
        rw [pow_succ', ← mul_assoc]
        exact (mul_lt_mul_of_pos_right h.wide (pow_pos g.pos s)).trans_le (h.gap k a b hla hlb hg)
      linarith only [hw,cap a s hs hsa,cap b s hs hsb]
  · intro a ha
    have hb := A.legal _ (A.mem a ha)
    rcases grouped a ha with heq | ⟨hka,hkb,_⟩
    · rw [← heq,dist_self,zero_add]
      by_cases hk : a.1 ≤ k
      · rw [show r a = g.rad a from ite_eq_left hk]
        exact le_mul_of_one_le_left (show 0 ≤ g.rad a from (pow_pos g.pos (a.1+1)).le) (by norm_num)
      · have hr : g.rad a ≤ r a := (anti (le_of_not_ge hk)).trans (scale a)
        linarith only [hr,scale a,hq]
    · have hp := (A.close a ha).2
      rw [R.eq _ _ (A.close a ha).1] at hp
      have hd := (gap_at_centers h k a _ ha hb hka hkb).2
      have hrad : g.rad a ≤ g.q^(k+1) := anti hka.le
      rw [show r (A.rep a) = R.size (A.rep a) from ite_eq_right (not_le.mpr hkb)]
      linarith only [hd,hp,hrad,R.lo (A.rep a),hcq,hq]
  · intro i _ hi
    refine ⟨ite_eq_left hi,?_⟩
    intro a ha he
    have hg := grouped a ha
    rw [he] at hg
    exact hg.resolve_right (fun hd => (not_lt.mpr hi) hd.2.1)
  · intro i _ hi
    exact le_trans (ite_eq_right (not_le.mpr hi)).le (R.hi i)

end HTRange.A
