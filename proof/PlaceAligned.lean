import PlaceDuplicate

/-!
# Agreement of the physical endpoint placements

A slice of a phase selects one position for each original slot.
Equality of the real addresses suffices for exact equality of the
packed smooth plot. The phases can have different lengths and use
different auxiliary compact cutoff radii.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear
open Rapid ThinArray AffinePlot Set Metric Filter Real Refinement
open Assembly.Address

variable {S : Type} {I : S → Type} {a : ∀ s, Addresses (I s)}
  {A : Weight (All I)} {L D : S → ℝ} {R T : Phases a} {h : Schedule a A.val L D}
  {F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {n : ℕ} {K H : ℝ}

def slice (u : All I → ℕ) := {x : All I × ℕ | x.2 = u x.1}

def atPosition (u : All I → ℕ) (τ : Fitted h R F P K n) :=
  Resident.mask (occupiedSet R (slice u)) τ

def physical (L D : S → ℝ) (s : S) (q : ℝ) (z : Placement.Space F P) : Placement.Space F P :=
  (shift (L s) (D s) q z.1,exp (-(L s+D s)) • z.2.1,z.2.2)

variable {σ : Simplex A ℝ (F × P) n} {τ : Fitted h R F P K n}
  {ν : Fitted h T F P H n} {u v : All I → ℕ}

lemma slice_present (he : τ.family = Placement.replicate h R σ) (t : Point n)
    (i : Nodes R) (hi : i.val.2 = u i.source) :
    ((atPosition u τ).sample (phase_suitable h R) t).val i = (σ.val i.source).val t := by
  change ((Simplex.mask (occupiedSet R (slice u)) τ.family).val i).val t = _
  rw [Simplex.mask_mem (show i ∈ occupiedSet R (slice u) from hi),he]
  rfl

lemma slice_absent (τ : Fitted h R F P K n) (t : Point n)
    (i : Nodes R) (hi : i.val.2 ≠ u i.source) :
    ((atPosition u τ).sample (phase_suitable h R) t).val i = 1 := by
  change ((Simplex.mask (occupiedSet R (slice u)) τ.family).val i).val t = _
  rw [Simplex.mask_out (show i ∉ occupiedSet R (slice u) from hi),constant_value]

theorem slice_graph (hk : 1 ≤ K) (he : τ.family = Placement.replicate h R σ)
    (hu : ∀ i, u i ≤ Phases.len R i) (s : S) (t : Point n) (x y : Placement.Space F P)
    (hxy : x ≠ y) :
    act (((atPosition u τ).output (phase_suitable h R) hk s).val t) x = y ↔
      ∃ i : All I, i.1 = s ∧ ∃ z : Placement.Space F P,
        physical L D i.1 (Phases.pos R i (u i)) z = x ∧
        physical L D i.1 (Phases.pos R i (u i)) (act ((σ.val i).val t) z) = y := by
  let m := (atPosition u τ).sample (phase_suitable h R) t
  apply (Plan.gather_graph hk m s x y hxy).trans
  constructor
  · rintro ⟨j,hj,z,hz,hy⟩
    have hp : j.val.2 = u j.source := by
      by_contra hn
      have e : m.val j = 1 := slice_absent τ t j hn
      rw [e] at hy
      exact hxy (hz.symm.trans hy)
    have e : m.val j = (σ.val j.source).val t := slice_present he _ _ hp
    rw [e] at hy
    exact ⟨j.source,hj,z,by rw [← hp]; exact hz,by rw [← hp];exact hy⟩
  · rintro ⟨i,hi,z,hz,hy⟩
    let j : Nodes R := ⟨(i,u i),hu i⟩
    refine ⟨j,hi,z,hz,?_⟩
    have e : m.val j = (σ.val i).val t := slice_present he _ j rfl
    rw [e]
    exact hy

theorem endpoints_equal (hk : 1 ≤ K) (hl : 1 ≤ H)
    (he : τ.family = Placement.replicate h R σ) (hf : ν.family = Placement.replicate h T σ)
    (hu : ∀ i, u i ≤ Phases.len R i) (hv : ∀ i, v i ≤ Phases.len T i)
    (e : ∀ i, Phases.pos R i (u i) = Phases.pos T i (v i)) (s : S) :
    (atPosition u τ).output (phase_suitable h R) hk s =
      (atPosition v ν).output (phase_suitable h T) hl s := by
  apply Plot.ext_smul
  intro t x
  let f := ((atPosition u τ).output (phase_suitable h R) hk s).val t
  let g := ((atPosition v ν).output (phase_suitable h T) hl s).val t
  have ha (y) (hxy : x ≠ y) : act f x = y ↔ act g x = y := by
    have H := slice_graph hk he hu s t x y hxy
    simp_rw [e] at H
    exact H.trans (slice_graph hl hf hv s t x y hxy).symm
  by_cases a : x = act f x
  · by_cases b : x = act g x
    · exact a.symm.trans b
    · exact (ha _ b).mpr rfl
  · exact ((ha _ a).mp rfl).symm

end HaefligerThurston.Placement.Linear
