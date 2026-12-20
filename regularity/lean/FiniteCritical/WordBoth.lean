import FiniteCritical.WordTime

/-!
# Both entries small, with the exact commutator count

The support radius is 3R+2. The constants are chosen from the input radius,
the finite list of actors and the derivative order, before the moving entries.
-/

noncomputable section

namespace Critical.Word

open Equiv Metric
open scoped commutatorElement

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} {R B δ ε σ : ℝ} {r n : ℕ} {v : E} {A b t : Perm E}

/-- Both entries are small, and the length is exact so this also works
for rows to be assembled in a common indexing scheme. -/
def Both (r : ℕ) (R a : ℝ) (m : ℕ) (z : Perm E) : Prop :=
  ∃ ps : List (Perm E × Perm E), ps.length = m ∧
    (∀ p ∈ ps, Small r R a p.1 ∧ Small r R a p.2) ∧ eval ps = z

theorem Both.mono {a c R' : ℝ} {m : ℕ} {z : Perm E} (h : Both r R a m z)
    (hR : R ≤ R') (ha : a ≤ c) : Both r R' c m z := by
  obtain ⟨ps,hl,hp,rfl⟩ := h
  exact ⟨ps,hl,fun p h => ⟨(hp p h).1.mono hR ha,(hp p h).2.mono hR ha⟩,rfl⟩

theorem Both.one (r : ℕ) (R : ℝ) (m : ℕ) : Both r R 0 m (1 : Perm E) := by
  refine ⟨List.replicate m (1,1),List.length_replicate,?_,?_⟩
  · intro p hp
    obtain rfl := (List.mem_replicate.mp hp).2
    exact ⟨Small.one _ _,Small.one _ _⟩
  · induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,eval_cons,ih]; simp

theorem zero_id (h : Small r R 0 b) : b = 1 := by
  apply Perm.ext
  intro x
  have e : ‖b x - x‖ ≤ 0 := (h.size x).value
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm e (norm_nonneg _)))

theorem zero_word (xs : List ι) (A b : ι → Perm E)
    (hb : ∀ i ∈ xs, Small r R 0 (b i)) : word xs A b = 1 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.forall_mem_cons] at hb
    rw [word_cons,zero_id hb.1,ih hb.2]
    simp

/-- The two powers use the same moving ball, once backwards and once forwards.
Only the original smooth actor needs a conjugation estimate. -/
theorem Travel.fourPairs_small (h : Travel R v (n+1) t)
    (ht : Small r (R+‖v‖+1) δ t) (hi : Small r (R+‖v‖+1) δ t⁻¹)
    (hA : Actor R A) (hb : Small r R ε b) (hB : 1 ≤ B)
    (hc : ∀ a : ℝ, a ≤ 1 → ∀ f : Perm E, Small r (R+‖v‖+1) a f →
      Small r (R+‖v‖+1) (B*a) (A*f*A⁻¹))
    (he : ε ≤ 1) (hr : B*δ ≤ σ)
    (hl : (((n+1 : ℕ) : ℝ)+1)*letterCost r*(B*ε) ≤ σ) (hs : σ ≤ 1) :
    ∀ p ∈ fourPairs A (t^(n+1)) t b n,
      Small r (R+‖v‖+1) σ p.1 ∧ Small r (R+‖v‖+1) σ p.2 := by
  have hd := (le_mul_of_one_le_left ht.nonneg hB).trans hr
  have hw := h.comm A b hA.supp hb.supp
  intro p hp
  rcases List.mem_append.mp hp with h₁ | h₂
  · refine powerPairs_small ((hc δ (hd.trans hs) t ht).mono le_rfl hr) ?_ hl hs p h₁
    intro j hj
    rw [first_orbit A _ t b hj rfl hw]
    exact hc ε he _ (h.orbit_small hb (Nat.sub_le _ _))
  · refine powerPairs_small (hi.mono le_rfl hd) ?_ hl hs p h₂
    intro j hj
    exact (h.orbit_small hb hj).mono le_rfl (le_mul_of_one_le_left hb.nonneg hB)

variable [FiniteDimensional ℝ E] [Nontrivial E]

/-- Small-second to small-small conversion for an ordered actor word. -/
theorem word_small_both (r : ℕ) (xs : List ι) (A : ι → Perm E) (hR : 0 ≤ R)
    (hA : ∀ i ∈ xs, Actor R (A i)) :
    ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ b : ι → Perm E,
      (∀ i ∈ xs, Small r R ε (b i)) →
      Both r (3*R+2) (C*√ε) (4*xs.length) (word xs A b) := by
  obtain ⟨v,hv⟩ := exists_norm_eq E (show 0 ≤ 2*R+1 by positivity)
  obtain ⟨K,hK,hf⟩ := travel_family r hR (show 2*R < ‖v‖ by linarith)
  have hActor : ∀ g ∈ xs.map A, Actor (R+‖v‖+1) g := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hg
    exact (hA i hi).mono (by linarith [norm_nonneg v])
  obtain ⟨B,hB,hconj⟩ := Actor.list_bound r _ hActor
  have hC := hK.trans (splitCost_ge hK hB r)
  have hC' := zero_lt_one.trans_le hC
  refine ⟨(1 / splitCost r K B)^2,splitCost r K B,by positivity,hC,?_⟩
  intro ε he hε b hb
  rcases he.eq_or_lt with h0 | he'
  · subst ε
    rw [zero_word xs A b hb,Real.sqrt_zero,mul_zero]
    exact Both.one _ _ _
  obtain ⟨n,hm,he₁,hr,hl,hs⟩ := split_time r hK hB he' hε
  obtain ⟨t,ht,_,hstep,hinv⟩ := hf (n+1) hm
  refine ⟨allPairs xs A b (t^(n+1)) t n,allPairs_length _ _ _ _ _ _,?_,
    allPairs_eval _ _ _ _ _ _ rfl (fun i hi => ht.comm _ _ (hA i hi).supp (hb i hi).supp)⟩
  intro p hp
  obtain ⟨i,hidx,hp⟩ := List.mem_flatMap.mp hp
  have bound := ht.fourPairs_small hstep hinv (hA i hidx) (hb i hidx) hB
    (hconj _ (List.mem_map.mpr ⟨i,hidx,rfl⟩)) he₁ hr hl hs p hp
  rwa [show 3*R+2 = R+‖v‖+1 by linarith]

/-- The fixed list version of the corollary, with a prescribed linear
cost D for the original moving entries. -/
theorem fixed_small_both (r : ℕ) (F : List (Perm E)) (hR : 0 ≤ R)
    (hF : ∀ f ∈ F, Actor R f) {D : ℝ} (hD : 0 < D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ z : Perm E,
      Fixed (Small r R (D*ε)) F z → Both r (3*R+2) (C*√ε) (4*F.length) z := by
  obtain ⟨c,C,hc,hC,h⟩ := word_small_both r (List.finRange F.length) F.get hR
    (fun i _ => hF _ (F.get_mem i))
  have hC' := zero_lt_one.trans_le hC
  refine ⟨c/D,C*√D,by positivity,by positivity,?_⟩
  intro ε he hε z hz
  obtain ⟨b,hb,rfl⟩ := hz.toWord
  have he' : D*ε ≤ c := by rw [mul_comm]; exact (le_div_iff₀ hD).mp hε
  have q := h _ (mul_nonneg hD.le he) he' b (fun i _ => hb i)
  rwa [List.length_finRange,Real.sqrt_mul hD.le,← mul_assoc] at q

end Critical.Word
