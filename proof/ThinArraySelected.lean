import ThinArrayAcross

/-!
# Actual uniform-coordinate slit tail comparison

The exterior mark is exactly eventual identity on the entire open
selected sheet. There is a single discard for all points in the sheet.
Periods and the sizes of prescribed collars may depend on the slot.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Sheet
open Filter Set Metric Real Tail Tail.Bar

variable {I D J P : Type} [Fintype J] [DecidableEq J]
  [NormedAddCommGroup D] [NormedAddCommGroup P]
  [NormedSpace ℝ D] [NormedSpace ℝ P]
  {a : Weight I} {w : Witness a} {L : I → J → ℝ} {n p : ℕ}

abbrev Background (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedAddCommGroup P] [NormedSpace ℝ D] [NormedSpace ℝ P]
    (L : I → J → ℝ) := periodic a (cuts D P L)

abbrev Compact (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedAddCommGroup P] [NormedSpace ℝ D] [NormedSpace ℝ P]
    (L : I → J → ℝ) := compactBand a (cuts D P L)

abbrev Exterior (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedAddCommGroup P] [NormedSpace ℝ D] [NormedSpace ℝ P]
    (L : I → J → ℝ) (j : J) :=
  exteriorOf a (cuts D P L) (fun i => slab D P j (L i j))

theorem exterior_iff (hL : ∀ i j, 1 ≤ L i j) {x : I → Equiv.Perm (E D J P)}
    (h : Fast w x) (hc : Paired (cuts D P L) x) (j : J) :
    (⟨h.classOf,(periodic_iff h).mpr hc⟩ : Background a D P L) ∈ Exterior a D P L j ↔
      ∀ᶠ i in cofinite, ∀ z ∈ slab D P j (L i j), x i z = z := by
  change h.classOf ∈ (exterior a (fun i => slab D P j (L i j))).mark ↔ _
  rw [Region.mem h]
  constructor
  · rintro ⟨v,R,_,he⟩
    filter_upwards [he] with i hi
    intro z hz
    apply hi
    intro hn
    have h₀ := hn z hz
    rw [dist_self] at h₀
    exact (exp_pos _).not_ge h₀
  · intro he
    obtain ⟨ε,hε,hu⟩ := hc
    obtain ⟨R,hr,hR⟩ := ((eventually_ge_atTop 0).and
      (tendsto_exp_neg_atTop_nhds_zero.eventually_le_const
        (lt_min hε (by norm_num : (0:ℝ)<1)))).exists
    refine ⟨w,R,hr,?_⟩
    filter_upwards [he,hu] with i hi hj
    intro z hz
    change ¬ ∀ y ∈ slab D P j (L i j), exp (-R) ≤ dist z y at hz
    push Not at hz
    obtain ⟨y,hy,hd⟩ := hz
    exact across hL (h.smooth i).continuous hi hj hy (hd.trans_le hR)

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

theorem comparison (hL : ∀ i j, 1 ≤ L i j)
    (hp : 0 < p) (h : Vanishes (tails a D ((J → ℝ) × P)) p) (hn : n ≤ p) :
    Function.Bijective (Discrete.inclusion (Compact a D P L) n) :=
  periodic_comparison (guarded _ _ hL) hp h hn

theorem selected_vanishes {K : Type} (f : K → J) (j : K) (hL : ∀ i j, 1 ≤ L i j)
    (hp : 0 < p) (h : Vanishes (tails a D ((J → ℝ) × P)) p) (hn : n ≤ p) :
    Subsingleton (Homology (Discrete.selected (Compact a D P L)
      (fun k => Exterior a D P L (f k))) n) := by
  have he : Selected (band a D (J → ℝ) P) (fun k i => slab D P (f k) (L i (f k))) := by
    intro w R hr
    filter_upwards [selected a D P hL w R hr] with i hi
    exact fun x hx k => hi x hx (f k)
  exact periodic_selected (guarded _ _ hL) hp h he j hn

theorem comparison_two (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (hL : ∀ i j, 1 ≤ L i j) (hn : n ≤ 2) :
    Function.Bijective (Discrete.inclusion (Compact a D P L) n) :=
  comparison hL (by decide : 0 < 2) (vanishes_two a D ((J → ℝ) × P)) hn

theorem selected_two (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    {K : Type} (f : K → J) (j : K) (hL : ∀ i j, 1 ≤ L i j) (hn : n ≤ 2) :
    Subsingleton (Homology (Discrete.selected (Compact a D P L)
      (fun k => Exterior a D P L (f k))) n) :=
  selected_vanishes f j hL (by decide : 0 < 2) (vanishes_two a D ((J → ℝ) × P)) hn

end HaefligerThurston.ThinArray.Sheet
