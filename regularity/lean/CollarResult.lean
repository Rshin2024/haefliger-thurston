import CollarHigh
import TameSobolev

/-!
# Same-order shrinking-collar estimate in the row assembly norms

For each order the two low-order gauge estimates and the two high-order
Sobolev estimates hold on the same list. The cutoff for an order does
not depend on the input map, either radius, or the particular word.
-/

noncomputable section
namespace HaefligerThurston.Collar.Sobolev
open MeasureTheory Metric Set Rapid
open HaefligerThurston.Factor.Coordinates HaefligerThurston.Factor.Geometry
open HaefligerThurston.Factor.Geometry.Data
open scoped ContDiff

variable {I : Type} [Fintype I] [DecidableEq I]
  (μ : Measure (Space I)) [μ.IsAddHaarMeasure]
  {n m : ℕ} {f : Space I → Space I} {g h : Diff (Space I)} {M : ℝ}

open HaefligerThurston.Factor HaefligerThurston.Factor.Concrete
open HaefligerThurston.Summation HaefligerThurston.Tame

structure Result (μ : Measure (Space I)) (J : ℕ) where
  s : ℕ
  c : ℝ
  star : ℝ
  cut : ℕ → ℝ
  K : ℕ → ℝ
  a : ℕ → ℕ
  positive : 0 < c ∧ 0 < star ∧ star ≤ 1 ∧ ∀ n, 0 < cut n ∧ 1 ≤ K n
  factor : ∀ (r : Radius) (b : Param) (g : Diff (Space I)), Inside g.val r.val →
    ∀ d : ℝ, 0 < d → d ≤ star → gauge g (s+3) ≤ c*d^17 →
    ∃ w : Summation.Word (Diff (Space I)), w.length ≤ J ∧ val w = g ∧
      ∀ z ∈ w, Inside z.1.val (r.val+b.val) ∧ Inside z.2.val (r.val+b.val) ∧
        ∀ n, d ≤ cut n →
          gauge z.1 n ≤ K n * b.val⁻¹^(a n) * d ∧
          gauge z.2 n ≤ K n * b.val⁻¹^(a n) * gauge g (s+n) / d^8 ∧
          sob μ (s+n) z.1 ≤ K n * b.val⁻¹^(a n) ∧
          sob μ (s+n) z.2 ≤ K n * b.val⁻¹^(a n) * (1+sob μ (s+n) g) / d^8

variable {μ} {J : ℕ}

theorem UnitEstimate.collar (P : UnitEstimate μ J) : Nonempty (Result μ J) := by
  choose p hp using P.transfer
  refine ⟨⟨P.s,P.threshold,P.limit,P.cut,fun n => (p n).c,fun n => (p n).k,
    ⟨P.threshold_pos,P.limit_pos,P.limit_le,fun n => ⟨(P.pos.2.2 n).1,(p n).large⟩⟩,?_⟩⟩
  intro r b g hg d hd hu hs
  obtain ⟨w,l,v,e⟩ := P.prepare r hg hd hu hs
  have h := return_word three r b w hg v (fun z hz => ⟨(e z hz).1,(e z hz).2.1⟩)
  refine ⟨onWord (transport I r b) w,h.1.trans_le l,h.2.1,?_⟩
  intro z hz
  have h₁ := h.2.2 z hz
  obtain ⟨u,ht,rfl⟩ := List.mem_map.mp hz
  exact ⟨h₁.1,h₁.2,fun n hcut => hp n r b g u d hd hu hcut (e u ht)⟩

variable [Nonempty I]

theorem of_available (u : Schedule) (hs : Module.finrank ℝ (Space I)+2 ≤ 2*u.s)
    (h : Factor.Jets.Available u (q μ u.s) (N μ u.s) (targets I)) :
    Nonempty (Result μ (u.low+2*u.patches)) :=
  (unit_estimate μ u hs h).elim UnitEstimate.collar

theorem of_low {m : ℕ} (a : Atlas (Space I)) (h : LowFrequency μ m) :
    Nonempty (Result μ (m+2*a.m)) := by
  obtain ⟨u,hl,hp,hs,H⟩ := available_of_low a h
  simpa only [hl,hp] using of_available u hs H

/-- Both the rapid splitting and the no-loss collar estimate follow
from the same unit scale schedule. -/
theorem both_of_low {m : ℕ} (h : LowFrequency μ m) :
    ∃ J : ℕ, Nonempty (Rapid.Estimate (Space I) 1 J) ∧ Nonempty (Result μ J) := by
  obtain ⟨a⟩ := has_atlas (Space I)
  exact ⟨_,estimate_of_low a h,of_low a h⟩

end HaefligerThurston.Collar.Sobolev
