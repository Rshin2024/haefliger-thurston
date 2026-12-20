import Range.MChase
import Range.MPairBridge
import Range.MVariantEquiv

/-!
# Vanishing below the current degree for the exterior quotient

Only full marked vanishing in lower degrees is used here. A column of
a + 1 variants is an ordinary marked model with one more block of length a.
-/
noncomputable section
namespace HTRange
open FiniteOrderTools.Placement.Linear FiniteTransport

variable {n r p : ℕ} {M : Marks}

def cechRows (n r : ℕ) (M : Marks) (U : Set (E n)) : Rows (N n r M U) where
  h := hd n r M U
  grade := hd_grade
  commute := hd_d
  sq := hd_sq
  exact := hd_exact
  onto := hd_onto

private theorem retract_fill {L K : Model} (f : Model.Map L K) (g : Model.Map K L)
    (h : ∀ z, g.linear (f.linear z) = z) {j : ℕ} (e : Fill K j) : Fill L j := by
  apply (L.complex.vanishes j).mpr
  intro z hz
  have hv := (K.complex.vanishes j).mp e (f.chain.onCycles j hz)
  have hu : g.linear (f.linear z) ∈ L.complex.bounds j := g.chain.onBounds j hv
  rwa [h] at hu

theorem lower_variants (low : Lower n r p) (M : Marks) (a j : ℕ) (hj : j < p) :
    Fill (N n r M Set.univ (a+1)) j :=
  retract_fill (select n r M Set.univ a) (assemble n r M Set.univ a)
    (pair_linear_inverse _ _ (fun _ x => assemble_select x)) (low (M.plus a) j hj)

theorem lower_Z (low : Lower n r p) (M : Marks) (j : ℕ) (hj : j < p) :
    Fill (Z n r M Set.univ) j :=
  retract_fill (writeZero n r M Set.univ) (readZero n r M Set.univ) readZero_writeZero
    ((cechRows n r M Set.univ).fill_augmented
      (fun a i hi => lower_variants low M a i (hi.trans_lt hj)))

#print axioms lower_Z
end HTRange
