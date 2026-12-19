import SlitCells

/-!
# Actual strip regions on a disjoint union of translated cells
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit.Cells
open Rapid Set Filter Metric Real
open ThinArray.Sheet (E)

variable {I D J P K Q H : Type} [Fintype J]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  {a : Weight I} {p : ℕ} (R : Cells I K J) (B : H → Coordinates I (E D J P) (ℝ × Q)) (j : H)

def block (a : Weight I) (k : K) : Layers a (E D J P) H :=
  (Layers.strips a B (R.room D P k) j).shift (R.centerAt D P k)

omit [FiniteDimensional ℝ Q] in
lemma block_zone (k : K) (s : Finset H) (w : Witness a) (r : ℝ) (i : I) (z : E D J P) :
    z ∈ ((R.block B j a k).patch s).area.zone w r i ↔
      let y := z - R.centerAt D P k i
      ‖y‖ ≤ r ∧ y ∈ (R.room D P k).data.allows i (w.val i) r ∧
        (‖((B j).e i y).1‖ ≤ exp (-w.val i)*r ∨
          ∃ l ∈ s, ‖((B l).e i y).1‖ ≤ exp (-w.val i)*r) := by
  let y := z - R.centerAt D P k i
  let U := R.room D P k
  let F := Uniform.list B U j
  change y ∈ closedBall 0 r ∩ (F.stage s).data.allows i (w.val i) r ↔ _
  rw [mem_inter_iff,mem_closedBall_zero_iff,F.covers]
  have e (l : H) : y ∈ (F.part l).data.allows i (w.val i) r ↔
      ‖((B l).e i y).1‖ ≤ exp (-w.val i)*r ∧ y ∈ U.data.allows i (w.val i) r :=
    and_congr ((B l).normal.strip_iff ..) Iff.rfl
  change ‖y‖ ≤ r ∧ (y ∈ (F.part j).data.allows i (w.val i) r ∨
    ∃ l ∈ s, y ∈ (F.part l).data.allows i (w.val i) r) ↔ _
  simp_rw [e]
  constructor
  · rintro ⟨h,(⟨hh,hr⟩|⟨l,hl,hh,hr⟩)⟩
    · exact ⟨h,hr,Or.inl hh⟩
    · exact ⟨h,hr,Or.inr ⟨l,hl,hh⟩⟩
  rintro ⟨h,hr,hh|⟨l,hl,hh⟩⟩
  · exact ⟨h,Or.inl ⟨hh,hr⟩⟩
  exact ⟨h,Or.inr ⟨l,hl,hh,hr⟩⟩

omit [FiniteDimensional ℝ Q] in
lemma block_open {k : K} {s : Finset H} {w : Witness a} {r : ℝ} {i : I} {z : E D J P}
    (hz : z ∈ ((R.block B j a k).patch s).area.zone w r i) :
    R.Open k i z := R.open_of_allowed ((R.block_zone B j _ _ _ _ _ _).mp hz).2.1

omit [FiniteDimensional ℝ Q] in
theorem separate (a : Weight I) : Layers.Apart (R.block B j a) := by
  intro k l h s w r hr i
  exact disjoint_left.mpr fun _ hz hy =>
    R.disjoint h i (R.block_open B j hz) (R.block_open B j hy)

theorem block_resolves (a : Weight I) (k : K) (hp : 0 < p) (h : Family.Low I Q p) :
    (R.block B j a k).Resolves p :=
  (Layers.strips_resolve a B _ _ hp h).shift _

variable [Fintype K]

def layers (a : Weight I) : Layers a (E D J P) H := Layers.total (R.block B j a)

theorem resolve (a : Weight I) (hp : 0 < p) (h : Family.Low I Q p) :
    (R.layers B j a).Resolves p :=
  Layers.total_resolves _ (R.separate B j a) hp (fun _ => R.block_resolves B j a _ hp h)

def Guards (C : I → Set (E D J P × E D J P)) :=
  ∀ i z v, (z,v) ∈ C i → ∀ k, R.Away k i z ∧ R.Away k i (z+v)

def Contained {L : Type} (S : L → I → Set (E D J P)) :=
  ∀ k i, ∀ z : E D J P, R.Open k i z → ∀ l, z ∈ S l i

omit [FiniteDimensional ℝ Q] in
theorem clear {C : I → Set (E D J P × E D J P)} (h : R.Guards C) (a : Weight I)
    (s : Finset H) : Clear ((R.layers B j a).patch s).area C := by
  intro w r _
  refine ⟨R.floor*exp (-r),mul_pos R.positive (exp_pos _),Eventually.of_forall ?_⟩
  intro i z v hv y hy
  have he {u x : E D J P} (e : dist u x < R.floor * exp (-r)) (h₀ : ∀ k, R.Away k i x) :
      u ∉ ((R.layers B j a).patch s).area.zone w r i := by
    intro hu
    obtain ⟨k,hk⟩ := (Layers.total_zone _ _ _ _ _ _).mp hu
    exact R.away_of_near (h₀ k) e ((R.block_zone B j _ _ _ _ _ _).mp hk).2.1
  exact ⟨he hy (fun k => (h i z v hv k).1),he (x:=z+v) (by rw [dist_add_right];exact hy)
    (fun k => (h i z v hv k).2)⟩

omit [FiniteDimensional ℝ Q] in
theorem inside {L : Type} {S : L → I → Set (E D J P)} (h : R.Contained S) (a : Weight I) :
    (R.layers B j a).Inside S := by
  intro s w r _
  refine Eventually.of_forall (fun i z hz => ?_)
  obtain ⟨k,hk⟩ := (Layers.total_zone _ _ _ _ _ _).mp hz
  exact h k i z (R.block_open B j hk)

end HaefligerThurston.ThinArray.Slit.Cells
