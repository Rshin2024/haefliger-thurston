import RapidLinear
import RowsTestCase
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! Transport the input scale and the ordinary commutator choice
between linear coordinates. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Assembly HaefligerThurston.Shifts
open HaefligerThurston.Summation
open Filter Metric Set

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] (e : E ≃L[ℝ] F)
  [ProperSpace E] [ProperSpace F]

lemma linear_decays {I : Type} {w : I → ℝ} {u : I → Diff E} (h : Decays w u) :
    Decays w (linearChange e ∘ u) :=
  gauge_sub.mpr fun n => (rate_scale (linearCost_nn e n) (gauge_sub.mp h n)).smaller
    (fun i => linear_gauge e (u i) n)

lemma linear_both {I : Type} {w : I → ℝ} {u : I → Diff E} (h : Both w u) :
    Both w (linearChange e ∘ u) := by
  have eq : (linearChange e ∘ u)⁻¹ = linearChange e ∘ u⁻¹ := by
    funext i
    exact (map_inv (linearChange e) (u i)).symm
  exact ⟨linear_decays e h.1,eq.symm ▸ linear_decays e h.2⟩

lemma linear_sequences {u : ℕ → Diff E} (h : Sequences u) :
    Sequences (linearChange e ∘ u) := by
  obtain ⟨a,r,b⟩ := h
  exact ⟨linear_both e a,_,fun i => linear_inside e (u i) (b i) (linear_region e r)⟩

lemma linear_columns {m : ℕ} {u : ℕ → ℕ → Diff E} (a : Columns u m 1)
    (h : MapsTo e (closedBall 0 1) (closedBall 0 1)) :
    Columns (fun j => linearChange e ∘ u j) m 1 :=
  fun k hk => ⟨linear_both e (a k hk).1,fun i => linear_inside e _ ((a k hk).2 i) h⟩

def changeInitial {m : ℕ} (x : Initial E m)
    (h : MapsTo e (closedBall 0 1) (closedBall 0 1)) : Initial F m where
  a k := linearChange e ∘ x.a k
  b k := linearChange e ∘ x.b k
  supportA := linear_columns e x.supportA h
  supportB := linear_columns e x.supportB h
  closes := by
    filter_upwards [x.closes] with i hi
    have u := congrArg (linearChange e).toMonoidHom hi
    rw [rowProduct,map_run,map_one] at u
    simp only [map_commutatorElement] at u
    exact u

def Choice.transport {J : ℕ} (P : Choice F 1 J)
    (h : MapsTo e (closedBall 0 1) (closedBall 0 1)) : Choice E 1 J where
  list u := onWord (linearChange e).symm.toMonoidHom (P.list (linearChange e u))
  width u := by rw [length_onWord];exact P.width _
  valid := by
    intro u hu
    filter_upwards [P.valid (linear_sequences e hu)] with i hi
    intro hs
    have he : MapsTo e (closedBall 0 ((1:ℕ):ℝ)) (closedBall 0 ((1:ℕ):ℝ)) := by
      simpa using h
    simp only [Function.comp_apply] at hi
    rw [val_map,hi (linear_inside e _ hs he)]
    exact MulEquiv.symm_apply_apply _ _
  series := by
    intro u hu k
    obtain ⟨a,b⟩ := P.series (linear_sequences e hu) k
    simp only [entry_onWord]
    exact ⟨linear_sequences e.symm a,linear_sequences e.symm b⟩

end HaefligerThurston.Rapid
