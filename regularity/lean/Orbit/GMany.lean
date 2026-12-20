import Orbit.GBounds
import Orbit.GTorus

/-! # A single family of independent cycles in both transport models -/
noncomputable section
namespace HTOrbit.G
open FiniteOrderTools.Strip HTNegative.Reverse
variable {d : Shape}

/-- A nonzero finite linear combination cannot bound even after forgetting
joint regularity, since its finite filling would yield a bar certificate. -/
theorem many_tori (h : M.IndependentFamily d) :
    ∃ z : M.Branch → (joint d).Ch d.p,
      (∀ b, Closed (joint d) d.p (z b)) ∧
      ∀ (l : ℕ) (t : Fin l → M.Branch), Function.Injective t →
        ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 →
          ∀ w : (plots d).Ch (d.p+1), (plots d).d d.p w ≠
            ∑ j, a j • (toPlots d).push d.p (z (t j)) := by
  obtain ⟨δ,hδ,make⟩ := realize d
  obtain ⟨F,hF,ha,independent⟩ := h δ hδ
  choose z hz read using fun b => make (F b) (ha b) (hF b)
  refine ⟨z,hz,?_⟩
  intro l t ht a i hi w e
  have hread := congrArg (readLin d d.p) e
  rw [map_sum] at hread
  simp only [map_zsmul,read] at hread
  obtain ⟨k,v,C,hfill⟩ := bounds w hread
  exact independent l t ht a i hi k v C hfill

theorem plots_many (h : M.IndependentFamily d) :
    ManyCycles (plots d) (d.p-1) := by
  obtain ⟨z,hz,hn⟩ := many_tori h
  apply Many.pred (k := d.p) _ (NeZero.pos _)
  exact ⟨fun b => (toPlots d).push d.p (z b), fun b =>
    closed_push (toPlots d) (hz b), hn⟩

theorem joint_many (h : M.IndependentFamily d) :
    ManyCycles (joint d) (d.p-1) := by
  obtain ⟨z,hz,hn⟩ := many_tori h
  apply Many.pred (k := d.p) _ (NeZero.pos _)
  refine ⟨z,hz,?_⟩
  intro l t ht a i hi w he
  apply hn l t ht a i hi ((toPlots d).push (d.p+1) w)
  rw [Map.d_push,he,map_sum]
  simp only [map_zsmul]

#print axioms plots_many
#print axioms joint_many
end HTOrbit.G
