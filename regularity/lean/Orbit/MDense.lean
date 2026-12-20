import Orbit.MIsolate
import Disproof.AManyMasks
import Disproof.MBaire

/-!
The code at a slot is shared by all branches passing one finite bit test.
A finite tuple can isolate one branch by a test repeated arbitrarily late.
Only finitely many patterns of earlier active slots are possible. Passing to
a subsequence makes all the earlier choices constant at once.
-/
noncomputable section
namespace HTOrbit.M
open Filter

def marked (active : Branch → ℕ → Bool) (b : Branch) (a : Code) : Code :=
  fun j => if active b j then a j else 0

variable {d : Shape} {δ : ℝ} (Z : Batch d δ) (active : Branch → ℕ → Bool) (slot : ℕ → ℕ → ℕ)
    {l k : ℕ} {z : Fin l → ℤ} {i : Fin l} {w : Fin k → ℤ} {C a₀ : ℕ}

/-- The label of a possible dependence also records a bit test distinguishing one row. -/
def Bad (z : Fin l → ℤ) (i : Fin l) (w : Fin k → ℤ) (C a₀ : ℕ) (a : Code) : Prop :=
  z i ≠ 0 ∧ ∃ t : Fin l → Branch,
    (∀ n j, active (t j) (slot a₀ n) = true ↔ j = i) ∧
    Fills (d:=d) (∑ j, z j • torus (fun s => (Z.A s).patch (marked active (t j) a))) k w C

private theorem stabilize (N : ℕ) (t : ℕ → Fin l → Branch) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ n j m, m < N →
      active (t (φ n) j) m = active (t (φ 0) j) m := by
  let pattern : ℕ → Fin l → Fin N → Bool := fun n j m => active (t n j) m
  have he : ∃ᶠ n in atTop, ∃ c, pattern n = c :=
    (Eventually.of_forall fun n => ⟨pattern n, rfl⟩).frequently
  obtain ⟨c, hc⟩ := frequently_exists.mp he
  obtain ⟨φ, hφ, hp⟩ := extraction_of_frequently_atTop hc
  exact ⟨φ, hφ, fun n j m hm =>
    congrFun (congrFun ((hp n).trans (hp 0).symm) j) ⟨m, hm⟩⟩

private theorem impossible {P : (Fin d.p → Maps d) → Prop}
    (exp : ∀ s, P (fun b => (Z.A b).f s)) (st : Stable d P) (det : Obstructs d P)
    (hs : ∀ a₀ n, n ≤ slot a₀ n) (a : Code) (m : ℕ)
    (h : ∀ b : Code, ∀ r : ℕ, (∀ j, j < m → b j = a j) →
      ∃ c : Code, (∀ j, j < r → c j = b j) ∧ Bad Z active slot z i w C a₀ c) :
    False := by
  let N := slot a₀ m
  have hm : m ≤ N := hs a₀ m
  have get (n : ℕ) := h (probe a N n) (N+n+1) (fun j hj => by
    simp only [probe, hj.trans_le hm, ite_true])
  unfold Bad at get
  choose c hc hi t ht he using get
  obtain ⟨φ, hφ, hp⟩ := stabilize active N t
  let base : Fin l → Code := fun j => marked active (t (φ 0) j) a
  let row : Fin l → ℕ → Code := fun j n r =>
    if r < N then base j r else marked active (t n j) (c n) r
  have eq (n : ℕ) (j : Fin l) : row j (φ n) = marked active (t (φ n) j) (c (φ n)) := by
    funext r
    by_cases hr : r < N
    · simp only [row, hr, ite_true, base, marked, hp n j r hr, hc (φ n) r (by omega), probe]
    · simp [row, hr]
  have hot : Tracks (base i) N (row i) := by
    intro n r hr
    by_cases hlt : r < N
    · simp [row, probe, hlt]
    rcases lt_or_eq_of_le (not_lt.mp hlt) with hgt | rfl
    · simp [row, hlt, marked, hc n r hr, probe, hgt.ne']
    · have hit := (ht n m i).mpr rfl
      simp [row, marked, hc n N hr, probe, N, hit]
  have quiet (j : Fin l) (hj : j ≠ i) : Quiet (base j) N (row j) := by
    intro n r hr
    by_cases hlt : r < N
    · simp [row, before, hlt]
    rcases lt_or_eq_of_le (not_lt.mp hlt) with hgt | rfl
    · simp [row, hlt, marked, hc n r hr, probe, before, hgt.ne']
    · have miss : ¬ active (t n j) (slot a₀ m) = true := fun e => hj ((ht n m j).mp e)
      simp [row, marked, before, N, miss]
  apply isolate Z exp st det (hi 0) hot quiet hφ (w := w) (C := C)
  intro n
  simp_rw [eq n]
  exact he (φ n)

/-- A single code produces the entire independent family. -/
theorem dense_family {P : (Fin d.p → Maps d) → Prop}
    (gen : Produces d P) (st : Stable d P) (det : Obstructs d P) : IndependentFamily d := by
  intro δ hδ
  obtain ⟨Z,exp⟩ := batch gen δ hδ
  obtain ⟨α, s, hs, sep⟩ := HTNegative.Many.masks
  let Label := Σ l : ℕ, Σ k : ℕ, (Fin l → ℤ) × Fin l × (Fin k → ℤ) × ℕ × ℕ
  let P : Label → Code → Prop :=
    fun ⟨_, _, z, i, w, C, a₀⟩ => Bad Z α s z i w C a₀
  have good : ∃ a : Code, ∀ j, ¬ P j a := by
    by_contra! cover
    obtain ⟨⟨l, k, z, i, w, C, a₀⟩, a, m, h⟩ := HTNegative.M.dense_shape P cover
    exact impossible Z α s exp st det hs a m (z := z) (i := i) (w := w) (C := C) (a₀ := a₀) h
  obtain ⟨a, ha⟩ := good
  refine ⟨fun b i => (Z.A i).patch (marked α b a),
    fun b i => (Z.A i).small _,fun b => Z.separated _,?_⟩
  intro l t ht z i hi k w C he
  obtain ⟨a₀, hd⟩ := sep t ht i
  exact ha ⟨l, k, z, i, w, C, a₀⟩ ⟨hi, t, hd, he⟩

end HTOrbit.M


