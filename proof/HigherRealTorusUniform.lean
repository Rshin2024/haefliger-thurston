import HigherRealTorusData

/-! Simultaneous compact and global derivative bounds. The period
lattice has a fixed compact fundamental closure. -/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Smooth Prefix.Phase Evaluation

variable {ι J K' : Type} [Fintype ι] [DecidableEq ι] {f : Family ι J}
  {n r m : ℕ} {δ A : ℝ}

def Per (f : Family ι J) := ∀ p, Periodic (standard ι) (f p).val

lemma periodic_jet {u : Fun ι} (h : Periodic (standard ι) u.val) (l : List ι) :
    Periodic (standard ι) (fun x => jet u x l) := by
  induction l generalizing u with
  | nil => exact h
  | cons i l ih =>
    intro v x
    simp only [jet_cons]
    exact ih (u:=Evaluation.d i u) (h.dir (smooth u) (unit i)) v x

lemma representative_bound (ι : Type) [Fintype ι] :
    ∃ B : ℝ, ∀ x : Space ι, ∃ v : Lattice (standard ι), ‖v.val+x‖ ≤ B := by
  let b := standard ι
  obtain ⟨B,hB⟩ := (ZSpan.fundamentalDomain_isBounded b).isCompact_closure.exists_bound_of_continuousOn
    (continuous_id (X:=Space ι)).continuousOn
  refine ⟨B,fun x => ?_⟩
  obtain ⟨v,hv,_⟩ := ZSpan.exist_unique_vadd_mem_fundamentalDomain b x
  exact ⟨v,hB _ (subset_closure hv)⟩

lemma Uniform.global (h : Uniform n δ f) (hp : Per f) (r m : ℕ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p H, Test p n δ H r m A → All H r m C (f p) := by
  obtain ⟨B,hB⟩ := representative_bound ι
  obtain ⟨C,hC,hf⟩ := h r m A hA B
  refine ⟨C,hC,fun p H ht x l hl => ?_⟩
  obtain ⟨v,hv⟩ := hB x
  rw [← show jet (f p) (v.val+x) l = jet (f p) x l from periodic_jet (hp p) l v x]
  exact hf p H ht _ hv l hl

variable [Fintype K'] {F : K' → Family ι J}

lemma common (h : ∀ i, Tame (F i)) :
    ∃ n δ, 0 < δ ∧ ∀ i, Uniform n δ (F i) := by
  choose n δ hd e using h
  obtain ⟨b,hb,hb'⟩ : ∃ b, 0 < b ∧ ∀ i, b ≤ δ i := by
    cases isEmpty_or_nonempty K' with
    | inl he => exact ⟨1,zero_lt_one,fun i => isEmptyElim i⟩
    | inr he =>
      obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ δ Finset.univ_nonempty
      exact ⟨δ i,hd _,fun j => hi _ (Finset.mem_univ j)⟩
  exact ⟨Finset.univ.sup n,b,hb,fun i => (e i).weaken (Finset.le_sup
    (f:=n) (Finset.mem_univ i)) (hb' i)⟩

lemma common_bounds (h : ∀ i, Uniform n δ (F i)) (r m : ℕ) (hA : 0 ≤ A) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i p H, Test p n δ H r m A → ∀ x : Space ι,
      ‖x‖ ≤ B → At H r m C (F i p) x := by
  choose c hc e using fun i => h i r m A hA B
  exact ⟨∑ i, c i, Finset.sum_nonneg (fun i _ => hc i),fun i p H ht x hx =>
    (e i p H ht x hx).enlarge (zero_le_one.trans ht.large)
      (Finset.single_le_sum (f:=c) (fun j _ => hc j) (Finset.mem_univ i))⟩

lemma global_bounds (h : ∀ i, Uniform n δ (F i)) (hp : ∀ i, Per (F i))
    (r m : ℕ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i p H, Test p n δ H r m A → All H r m C (F i p) := by
  choose c hc e using fun i => (h i).global (hp i) r m hA
  exact ⟨∑ i, c i, Finset.sum_nonneg (fun i _ => hc i),fun i p H ht x =>
    (e i p H ht x).enlarge (zero_le_one.trans ht.large)
      (Finset.single_le_sum (f:=c) (fun j _ => hc j) (Finset.mem_univ i))⟩

lemma high_bounds (h : ∀ i, Uniform n δ (F i)) (hp : ∀ i, Per (F i)) (r : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i (p : Data ι J) M, 1 ≤ M → p.t.val ≤ δ → Low p n →
      High p 1 (r+n) 0 M → All 1 r 0 (C*M) (F i p) := by
  obtain ⟨C,hC,e⟩ := global_bounds h hp r 0 (by positivity : (0:ℝ) ≤ 8^(r*r))
  refine ⟨C,hC,fun i p M hM ht hl hh x => ?_⟩
  obtain ⟨H,hH,hB,hw⟩ := choose_scale (ι:=ι) hM r
  have hq : Test p n δ H r 0 (8^(r*r)) :=
    ⟨ht,hl,hH,fun j => by simpa using hw _ n (hl j) (hh j)⟩
  exact discard_weight hH hC hB (by omega) (e i p H hq x)

lemma small {X : ι → Family ι J} (hd : 0 < δ) (h : ∀ i, Uniform n δ (X i))
    (hp : ∀ i, Per (X i)) :
    ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∀ p : Data ι J, p.t.val ≤ ε → Low p (n+1) →
      Evaluation.Small p.t.val (fun i => X i p) := by
  obtain ⟨C,hC,hF⟩ := global_bounds h hp 1 0 zero_le_one
  let A := (Fintype.card ι:ℝ)*C
  have ha : 0 ≤ A := by unfold A;positivity
  refine ⟨min δ (1/(2*(A+1))),by positivity,min_le_left _ _,?_⟩
  intro p ht hl
  have e := Test.base (r:=1) (n:=n) (le_min_iff.mp ht).1 (hl.down (by omega)) 0
  refine ⟨by rw [abs_of_pos p.t.property.1];exact p.t.property.2,C,?_,?_⟩
  · rw [abs_of_pos p.t.property.1,mul_assoc]
    have t := (le_div_iff₀ (by positivity : (0:ℝ)<2*(A+1))).mp (le_min_iff.mp ht).2
    change p.t.val * A ≤ 1/2
    linarith [p.t.property.1]
  · intro i j x
    have he := hF j p 1 e x [i] le_rfl
    rwa [one_pow,mul_one,jet_cons,jet_nil] at he

end HaefligerThurston.TorusCalc
