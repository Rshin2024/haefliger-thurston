import Family.AAlgebra
import Family.AFrame
import Family.AInvariant
import Family.ADisjoint
import Family.ARealization

/-! The exact logarithmic derivatives give two Hilbert coordinates.
The transport law is used only on forms of diffeomorphisms. -/
noncomputable section
namespace HTFamily.A
variable {d : ℕ} [NeZero d] {Z : Weight d} {T : Fin 2 → Maps d → Probe d}
  {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {a b : Maps d}

namespace Frame
variable (F : Frame Z T H)

omit [CompleteSpace H] in
lemma coord_action (hw : Waves Z T) (i : Fin 2) (ha : uniformD a) (hb : uniformD b)
    (hA : good (forms a)) (hB : good (forms b)) (hAB : good (forms (a*b))) (k : Key d) :
    inner ℝ (F.v i (forms (a*b)) - F.v i (forms b)) (F.p k) =
      inner ℝ (F.v i (forms a)) (F.p (move hb k)) := by
  rw [inner_sub_left, F.coeff i hAB, F.coeff i hB, F.coeff i hA,
    rule_of_forms hw i k ha hb hA hB hAB, add_sub_cancel_left]
  rfl

def values (hw : Waves Z T) (goodForm : ∀ {g : Maps d}, uniformD g → good (forms g)) :
    Values d H where
  v i a := F.v i (forms a)
  zero := fun i {_} ha hf => F.kill hw i (goodForm ha) hf
  same := fun i {_ _} ha hb hf => F.same hw i (goodForm ha) (goodForm hb) hf
  disjoint := by
    intro i x y hx hy hs
    rw [hx.forms_disjoint hy hs, F.add hw i (goodForm hx) (goodForm hy)]
  invariant := by
    intro i j x y z hx hy hz
    apply cyc_invariant F.p (move hz) (move_surj hz) (F.move_gram hz)
      ((cyc F.p).sub_mem (F.mem _ _) (F.mem _ _))
      ((cyc F.p).sub_mem (F.mem _ _) (F.mem _ _)) (F.mem _ _) (F.mem _ _)
    · exact F.coord_action hw i hx hz (goodForm hx) (goodForm hz) (goodForm (hx.mul hz))
    · exact F.coord_action hw j hy hz (goodForm hy) (goodForm hz) (goodForm (hy.mul hz))

lemma values_positive (goodForm : ∀ {g : Maps d}, uniformD g → good (forms g))
    (ha : uniformD a) (hb : uniformD b) (h : Experiment a b Z T) :
    0 < (F.values h.toWaves goodForm).B a b := by
  let hw := h.toWaves
  have va (i : Fin 2) := F.same hw i (goodForm ha) (hw.regular 0 1 uniformD_one) (flat_err h.left)
  have vb (i : Fin 2) := F.same hw i (goodForm hb) (hw.regular 1 1 uniformD_one) (flat_err h.right)
  change 0 < inner ℝ (F.v 0 (forms a)) (F.v 1 (forms b)) -
    inner ℝ (F.v 1 (forms a)) (F.v 0 (forms b))
  simp only [va, vb, F.at_principal hw, ite_true, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one,
    ite_false, inner_zero_left, sub_zero]
  exact F.positive hw

end Frame

theorem detect_of_good (goodForm : ∀ {g : Maps d}, uniformD g → good (forms g)) :
    GDetect d := by
  intro F G f g Z T hF hG hf hg hs h₁ h₂ h
  obtain ⟨⟨H, R⟩⟩ := realized d
  obtain ⟨P⟩ := frame_exists R h.toWaves
  let V := P.values h.toWaves goodForm
  exact ⟨V.cup, V.cocycle,
    V.detects hF hG hf hg hs h₁ h₂ (P.values_positive goodForm hf hg h), V.kill⟩

end HTFamily.A
