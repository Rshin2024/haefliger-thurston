import PathsThinStage

/-! The two inclusions and tail restriction agree on each original
simultaneous simplex, before passage to homology. -/

noncomputable section
namespace HaefligerThurston.Paths.Array
open ThinArray AffinePlot Filter Set
open Placement.Linear Placement.Linear.Model
open scoped Classical

variable {I J D P : Type} {a : Weight I} {b : Weight J} {n p : ℕ}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
open Placement.Linear.Initial (Stage weightInclusion)
open Assembly.Rates (Dominates)

variable {α β γ : Weight ℕ} (t : Stage α β γ) (N : ℕ) (w : Weight ℕ)
  (h : ∀ i, α.val (i+N) ≤ w.val i)
  (d : Dominates (fun i => (t.level (i+N):ℝ)) w.val)

lemma include_at (z : (family γ D P).A) :
    (weightInclusion (stage t N w h d).scales.dominates D P).linear
      ((weightInclusion (stage t N w h d).dominates D P).linear
        ((restrict γ D P N).linear z)) =
    (restrict β D P N).linear ((weightInclusion t.scales.dominates D P).linear
      ((weightInclusion t.dominates D P).linear z)) := by
  let T := stage t N w h d
  apply on_gen
    (f:=(weightInclusion T.scales.dominates D P).linear.comp
      ((weightInclusion T.dominates D P).linear.comp (restrict γ D P N).linear))
    (g:=(restrict β D P N).linear.comp
      ((weightInclusion t.scales.dominates D P).linear.comp (weightInclusion t.dominates D P).linear))
  intro m x
  simp only [AddMonoidHom.comp_apply,Model.Map.linear_gen]
  rfl

lemma include_class (z : (family γ D P).complex.H p) :
    (weightInclusion (stage t N w h d).scales.dominates D P).chain.map p
      ((weightInclusion (stage t N w h d).dominates D P).chain.map p
        ((restrict γ D P N).chain.map p z)) =
    (restrict β D P N).chain.map p ((weightInclusion t.scales.dominates D P).chain.map p
      ((weightInclusion t.dominates D P).chain.map p z)) := by
  obtain ⟨v,rfl⟩ := (family γ D P).complex.cls_surj p z
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg ((family (tail β N) D P).complex.cls p) (Subtype.ext (include_at t N w h d v.val))

variable (low : Below (D × P) (p+1)) (high : ∀ u : Weight ℕ, Lower u (ℝ × D) P (p+1))

include high

theorem initial_value (x : (family γ (ℝ × D) P).complex.cycles (p+1)) :
    (stage t N w h d).scales.rows.simultaneousValue (w:=(stage t N w h d).scales.L) rfl low
      ((slots w ℝ (D × P)).Q.cls (p+1) (initial t N w h d x)) =
    (restrict β (ℝ × D) P N).chain.map (p+1)
      ((weightInclusion t.scales.dominates (ℝ × D) P).chain.map (p+1)
        ((weightInclusion t.dominates (ℝ × D) P).chain.map (p+1)
          ((family γ (ℝ × D) P).complex.cls (p+1) x))) :=
  ((stage t N w h d).value low high ((family (tail γ N) (ℝ × D) P).complex.cls (p+1)
    (restricted N x))).trans (include_class t N w h d ((family γ (ℝ × D) P).complex.cls (p+1) x))

theorem initial_recover (x y : (family γ (ℝ × D) P).complex.cycles (p+1))
    (z : (family β (ℝ × D) P).complex.cycles (p+1))
    (eq : (family γ (ℝ × D) P).complex.cls (p+1) x =
      (family γ (ℝ × D) P).complex.cls (p+1) y)
    (slot : (slots γ (ℝ × D) P).eval y.val=(slots β (ℝ × D) P).eval z.val) :
    (stage t N w h d).scales.rows.simultaneousValue (w:=(stage t N w h d).scales.L) rfl low
      ((slots w ℝ (D × P)).Q.cls (p+1) (initial t N w h d x)) =
    (restrict β (ℝ × D) P N).chain.map (p+1)
      ((family β (ℝ × D) P).complex.cls (p+1) z) := by
  rw [initial_value t N w h d low high x,eq,t.recover_input (high β) y z slot]

end HaefligerThurston.Paths.Array
