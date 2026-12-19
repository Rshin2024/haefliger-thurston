import AnyClasses

/-! Low estimates and the exact factorization hypotheses for the five rules. -/
noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric
open HaefligerThurston
open scoped ContDiff

variable {μ : Measure (HaefligerThurston.DimSpace dim)} {J : ℕ} (P : Collar.Sobolev.Result μ J)
    (K : ℕ) (b : Budget)

def Short (i : ℕ) (x : ℝ) (M : ℕ → ℝ) :=
  Error P i x (Base P b i x M) (errWidth K b)

def Piece (i : ℕ) (x : ℝ) (M : ℕ → ℝ) :=
  Delivered P i x (Short P K b i x M)

def Target (i : ℕ) (x : ℝ) (M : ℕ → ℝ) :=
  Next K (Base P b i x M) (Piece P K b i x M)

def Aux (i : ℕ) (x : ℝ) (M : ℕ → ℝ) :=
  Allowed K (Base P b i x M) (Piece P K b i x M)

variable {P K b} {i : ℕ} {x : ℝ} {M : ℕ → ℝ} {g h : (HaefligerThurston.DimGroup dim)}

lemma target_inclusion (p : Target P K b i x M g) :
    Aux P K b i x M g := .inr p

lemma target_power (hx : 0 < x) (hu : x ≤ 1) (h : gauge g (coreDim dim) ≤ x^90)
    (a : Inside g.val (stageRadius (i+1)).val) :
    Principal (i+1) (x^2) g := by
  refine ⟨a,h.trans ?_⟩
  rw [←pow_mul]
  exact pow_le_pow_of_le_one hx.le hu (by decide)

structure Local (P : Collar.Sobolev.Result μ J) (K : ℕ) (b : Budget)
    (i : ℕ) (x C : ℝ) : Prop where
  chamber : Room P i x
  Cge : 1 ≤ C
  error : ∀ M g h, Bounded (Base P b i x M) K g → Tiny P b i x M h →
    Short P K b i x M (g*h*g⁻¹)
  fresh : ∀ M g, Target P K b i x M g → Principal (i+1) (x^2) g
  low : ∀ M g, Aux P K b i x M g → Inside g.val 2 ∧ gauge g (coreDim dim) ≤ C*x^2

variable (P K b)
theorem local_bounds : ∃ C : ℝ, 1 ≤ C ∧ AtScale (fun i x => Local P K b i x C) := by
  have k := depth_core P
  obtain ⟨C,hC,l⟩ := word_low (dim:=dim) K (depth P)
  have a := word_conjugation (dim:=dim) K (depth P) (4*(800-1)) 3000
    (core_ge.trans k) (by decide)
  have v := word_conjugation (dim:=dim) K (coreDim dim) 90 (2*32) core_ge (by decide)
  refine ⟨C,hC,(((room P).and l).and (a.and v)).map ?_⟩
  rintro i x hp hu ⟨⟨d,low⟩,action,fact⟩
  have act (M) (z : (HaefligerThurston.DimGroup dim)) (hz : Base P b i x M z) : gauge z (depth P+1) ≤ x^2 := hz.2.1
  have act' (M) (z : (HaefligerThurston.DimGroup dim)) (hz : Base P b i x M z) : gauge z ((coreDim dim)+1) ≤ x^2 :=
    (Rapid.gauge_mono z (Nat.succ_le_succ k)).trans (act _ _ hz)
  have supp (M) (z : (HaefligerThurston.DimGroup dim)) (hz : Bounded (Base P b i x M) K z) :
      Inside z.val (Post.outer i) := supported_word hz (fun _ h => h.1)
  have nxt (M) (z : (HaefligerThurston.DimGroup dim)) (hz : Target P K b i x M z) : Principal (i+1) (x^2) z := by
    rcases hz with h|⟨u,v,ha,hb,rfl⟩
    · have r := Delivered.low h
      exact target_power hp hu r.2 r.1
    obtain ⟨hv,hc⟩ := Delivered.low hb
    have h := (supp _ _ ha).enlarge (Post.stage_room i)
    refine ⟨((h.mul hv).mul h.inv).enlarge (by simp),?_⟩
    rw [←pow_mul]
    exact fact _ (act' M) u ha v hc
  refine ⟨d,hC,?_,nxt,?_⟩
  · intro M g h u z
    have r := supp _ g u
    exact ⟨((r.mul z.1.1).mul r.inv).enlarge (by simp),
      action _ (act M) _ u h z.1.2,conjugate_word u z.2⟩
  · intro M g hg
    rcases hg with hy|hy
    · exact ⟨(supp _ g hy).enlarge (Post.stage_inside i),
        (Rapid.gauge_mono g (k.trans (Nat.le_succ _))).trans (low _ (act M) g hy)⟩
    · have h := nxt M g hy
      refine ⟨h.1.enlarge (stageRadius _).property.2,h.2.trans ?_⟩
      exact (by simpa using pow_le_pow_of_le_one (sq_nonneg x) (pow_le_one₀ hp.le hu) (by decide : 1 ≤ 32) : (x^2)^32 ≤ x^2).trans
        (le_mul_of_one_le_left (by positivity) hC)

variable {P K b} {C : ℝ}

theorem Local.estimates (l : Local P K b i x C) (h : ∀ n, 0 ≤ M n) :
    Estimates J K (Aux P K b i x M) (Target P K b i x M) (Base P b i x M)
      (Tiny P b i x M) (Short P K b i x M) (Piece P K b i x M) where
  one := Base.one l.chamber.pos h
  aux _ h := .inl h
  action _ _ := l.error M _ _
  factor_one := .inl rfl
  factor_aux _ f := .inr (.inl f)
  fresh _ f := .inl f
  conj u x h₁ h₂ := .inr ⟨u,x,h₁,h₂,rfl⟩
  decompose _ := l.chamber.produce

end HaefligerThurston.Dimension
