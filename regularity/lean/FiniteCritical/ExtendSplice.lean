import FiniteCritical.ExtendSplit

/-!
# Joining an interior formula to the given field

All estimates on the interior formula use its actual jets. Eventual equality
on the open set transfers them to the joined field.
-/

noncomputable section
namespace Critical.Extend
open Equiv Set Metric Filter
open Critical.Overlap
open FiniteOrderTools
open scoped Topology

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {E : Set X} {f b : X → X} {r : ℕ} {A C R : ℝ}

def splice (E : Set X) (f b : X → X) (x : X) : X := by
  classical
  exact if x ∈ E then b x else f x

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem splice_out {x : X} (hx : x ∉ E) : splice E f b x = f x := by simp [splice,hx]

omit [NormedSpace ℝ X] in
theorem splice_eq (hE : IsOpen E) {x : X} (hx : x ∈ E) :
    splice E f b =ᶠ[𝓝 x] b := by
  filter_upwards [hE.mem_nhds hx] with y hy
  simp [splice,hy]

theorem splice_contDiff (hE : IsOpen E) (hb : ContDiffOn ℝ r b E) :
    ContDiffOn ℝ r (splice E f b) E := by
  intro x hx
  exact ((hb.contDiffAt (hE.mem_nhds hx)).congr_of_eventuallyEq
    (splice_eq hE hx)).contDiffWithinAt

theorem splice_jet (hE : IsOpen E) {x : X} (hx : x ∈ E) (j : ℕ) :
    iteratedFDeriv ℝ j (splice E f b) x = iteratedFDeriv ℝ j b x :=
  ((splice_eq hE hx).iteratedFDeriv ℝ j).eq_of_nhds

theorem splice_error (hE : IsOpen E) {x : X} (hx : x ∈ E) (j : ℕ) :
    iteratedFDeriv ℝ j (f-splice E f b) x = iteratedFDeriv ℝ j (f-b) x := by
  have h : f-splice E f b =ᶠ[𝓝 x] f-b := (EventuallyEq.refl _ _).sub (splice_eq hE hx)
  exact (h.iteratedFDeriv ℝ j).eq_of_nhds

theorem splice_little (hE : IsOpen E) (hl : Little E (f-b) r) :
    Little E (f-splice E f b) r := by
  intro η hη
  obtain ⟨δ,hδ,hd⟩ := hl η hη
  refine ⟨δ,hδ,?_⟩
  intro x hx hx' j hj
  rw [splice_error hE hx]
  exact hd x hx hx' j hj

theorem little_coeff (hE : IsOpen E) (hne : Eᶜ.Nonempty) {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (h : ∀ x ∈ E, ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤
      ω (depth E x) * depth E x ^ (r-j)) :
    Little E f r :=
  little_of_modulus hE hne hω (fun x hx j hj => (h x hx j hj).trans_eq (mul_comm _ _))

theorem scaled_modulus {ω : ℝ → ℝ} (hω : Tendsto ω (𝓝[>] 0) (𝓝 0))
    (A : ℝ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun t => A * ω (c*t)) (𝓝[>] 0) (𝓝 0) := by
  have ht : Tendsto (fun t : ℝ => c*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hi : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
      simpa using hi.const_mul c
    · exact eventually_nhdsWithin_of_forall (fun _ ht => mul_pos hc ht)
  simpa [Function.comp_def] using (hω.comp ht).const_mul A

theorem little_scaled (hE : IsOpen E) (hne : Eᶜ.Nonempty) {ω : ℝ → ℝ}
    (hω : Tendsto ω (𝓝[>] 0) (𝓝 0)) {c : ℝ} (hc : 0 < c)
    (h : ∀ x ∈ E, ∀ j ≤ r, ‖iteratedFDeriv ℝ j f x‖ ≤
      C * depth E x ^ (r-j) * ω (c * depth E x)) :
    Little E f r := by
  apply little_coeff hE hne (scaled_modulus hω C hc)
  intro x hx j hj
  exact (h x hx j hj).trans_eq (by ring)

variable [ProperSpace X] [Nontrivial X]

/-- The interface for a blend defined only on the exceptional set. -/
theorem factor_interior {D : Perm X} (hr : 1 ≤ r) (hD : Small r R C D)
    (hd : (D : X → X) - id = f)
    (hE : IsOpen E) (hB : E ⊆ closedBall (0:X) R) (hR : R < 1)
    (hb : ContDiffOn ℝ r b E) (hl : Little E (f-b) r)
    (hin : ∀ x ∈ E, ‖iteratedFDeriv ℝ r b x‖ ≤ A)
    (hoff : ∀ x, x ∉ E → ‖iteratedFDeriv ℝ r f x‖ ≤ A)
    (hs : 2 * Calculus.cost r * (C+A) ≤ 1) :
    ∃ G H : Perm X, D = G * H ∧ (H : X → X) - id = f-splice E f b ∧
      (G : X → X) - id = splice E f b ∘ H.symm ∧
      Small r R (A * (1 + Calculus.cost r)) G ∧ Small r R (C+A) H ∧
      Flat E (f-splice E f b) r (C+A) ∧ Rapid.Size (splice E f b) r A := by
  refine factor hr hD hd hE hB hR (splice_contDiff hE hb) (fun _ hx => splice_out hx)
    (splice_little hE hl) ?_ hoff hs
  intro x hx
  rw [splice_jet hE hx]
  exact hin x hx

end Critical.Extend
