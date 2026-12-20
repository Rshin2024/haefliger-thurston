import EvaluationRing
/-!
# Support control and simultaneous bounds for a finite tuple of families
-/
noncomputable section
namespace HaefligerThurston.Evaluation
open Smooth Metric
open Width (Param)
variable {ι J I : Type} [Fintype ι] [DecidableEq ι]
  {X : I → R ι J} {p : Data ι J} {r m n : ℕ} {H A : ℝ} {c : Param → ℝ}

def region (ι J : Type) [Fintype ι] [DecidableEq ι] (s : ℝ) : Ideal (R ι J) :=
  Ideal.comap (ring ι J).val (Jets.fiberIdeal (fun p : Data ι J =>
    Smooth.ideal ι (1+s*p.β.val)))

lemma region_stable (ι J : Type) [Fintype ι] [DecidableEq ι] (s : ℝ) :
    Jets.Stable (chart ι J) (region ι J s) :=
  fun i f hf p => Smooth.stable ι (1+s*p.β.val) i (f.val p) (hf p)

theorem substitution_support {s : ℝ} {J' : Type} (V : J' → R ι J)
    {f : MvPolynomial (Jets.Variables ι J') (Width.Ring ι)}
    (h : f ∈ Jets.lifted (A:=Width.Ring ι) (Width.ideal ι s) (Jets.Variables ι J')) :
    (substitute (fromWidth ι J) V).hom f ∈ region ι J s :=
  support (fromWidth ι J) V (I:=Width.ideal ι s) (K:=region ι J s) (fun _ ha p => ha p.β) h

lemma supported_box {s : ℝ} {f : R ι J} (hs : s ≤ 1) (h : f ∈ region ι J s)
    (p : Data ι J) : (atData p).hom f ∈ Smooth.ideal ι 2 := by
  intro x hx
  exact h p x (by
    have e := mul_le_mul_of_nonneg_right hs p.β.property.1.le
    linarith [p.β.property.2])

lemma jet_zero {r : ℝ} {x : Space ι} {f : Fun ι} (hf : f ∈ Smooth.ideal ι r)
    (hx : r < dist x 0) (l : List ι) : jet f x l = 0 := by
  induction l generalizing f with
  | nil => exact hf x hx
  | cons i l ih =>
    rw [jet_cons]
    exact ih (Smooth.stable ι r i f hf)

lemma On.all {f : Fun ι} (h : On H r m A f) (hH : 0 ≤ H) (hA : 0 ≤ A)
    (hf : f ∈ Smooth.ideal ι 2) : All H r m A f := by
  intro x
  by_cases hx : x ∈ box ι
  · exact h x hx
  intro l _
  rw [jet_zero hf (lt_of_not_ge (mt mem_closedBall.mpr hx)), abs_zero]
  positivity

lemma Uniform.common [Fintype I] (X : I → R ι J) :
    ∃ n c, Cheap c ∧ ∀ i, Uniform n c (X i).val := by
  have h (i : I) : Tame (X i).val := (X i).property
  choose n c hc hu using h
  refine ⟨∑ i, n i,_,Cheap.sum (s:=Finset.univ) (fun i _ => hc i), fun i => ?_⟩
  exact (hu i).weaken (Finset.single_le_sum (f:=n) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
    (fun p => Finset.single_le_sum (f:=fun i => c i p) (fun j _ => (hc j).nn p) (Finset.mem_univ i))

lemma Uniform.bounds [Fintype I] (h : ∀ i, Uniform n c (X i).val)
    (r m : ℕ) (ha : 0 ≤ A) :
    ∃ b, Cheap b ∧ ∀ i (p : Data ι J) H, Test p n c H r m A → On H r m (b p.β) ((X i).val p) := by
  apply Cheap.common (P:=fun i b => ∀ (p : Data ι J) H, Test p n c H r m A →
    On H r m (b p.β) ((X i).val p))
  · exact fun i => h i r m A ha
  · intro i _ _ h' e p H ht x hx
    exact (h' p H ht x hx).enlarge (zero_le_one.trans ht.large) (e p.β)

lemma Test.base (h : SmallAt p c) (hl : Low p (r+n)) (m : ℕ) :
    Test p n c 1 r m 1 :=
  ⟨h, hl.down (by omega), le_rfl, fun j x => at_one (hl j x) _⟩

lemma Uniform.small {X : ι → R ι J} (hc : Cheap c) (h : ∀ i, Uniform n c (X i).val)
    {s : ℝ} (hs : s ≤ 1) (hx : ∀ i, X i ∈ region ι J s) :
    ∃ b, Cheap b ∧ (∀ p, c p ≤ b p) ∧ ∀ p : Data ι J,
      SmallAt p b → Low p (n+1) → Small p.t.val ((atData p).hom ∘ X) := by
  obtain ⟨a,ha,he⟩ := Uniform.bounds h 1 0 zero_le_one
  let d := (2:ℝ) * Fintype.card ι
  have hd : 0 ≤ d := by unfold d; positivity
  refine ⟨_, hc.add ((Cheap.const hd).mul ha), fun p => le_add_of_nonneg_right
    (mul_nonneg hd (ha.nn p)), ?_⟩
  intro p hk hl
  have hk' : SmallAt p c := hk.weaken (fun w => le_add_of_nonneg_right (mul_nonneg hd (ha.nn w)))
  have ht := Test.base (r:=1) (n:=n) hk' (hl.down (by omega)) 0
  refine ⟨by rw [abs_of_pos p.t.property.1];exact p.t.property.2, a p.β, ?_, ?_⟩
  · rw [abs_of_pos p.t.property.1]
    unfold SmallAt d at hk
    have h0 := mul_nonneg p.t.property.1.le (hc.nn p.β)
    linarith
  · intro i j x
    have hu := (he j p 1 ht).all zero_le_one (ha.nn _) (supported_box hs (hx j) p) x [i] le_rfl
    rw [one_pow, mul_one, jet_cons, jet_nil] at hu
    exact hu

end HaefligerThurston.Evaluation
