import FinishPlace

/-! The ordinary step of the simultaneous induction. -/
noncomputable section
namespace HaefligerThurston.Finish
open Fourier Fourier.Tower Paths
open Smooth ThinArray
open Placement.Linear (slots family ordinary linearMap axis evaluate Below Relabel)
open Placement.Linear.Initial (homothety)
open Placement.Linear.Initial.One (weight rows slot_formula compression)
open scoped Classical Diagram
variable {ι D H : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q Unit}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  (B : Batch τ L t R m a Unit)

variable (e : Space ι ≃L[ℝ] ℝ × D × H) (l : ℝ)
  (z : (ordinary (Space ι)).complex.cycles (n+1))

omit [DecidableEq ι] [Nonempty ι] [FiniteDimensional ℝ D] [FiniteDimensional ℝ H] in
lemma uncompress (k : (ordinary (ℝ × D × H)).complex.cls (n+1) (compressed e l z) = 0) :
    z.val ∈ (ordinary (Space ι)).complex.bounds (n+1) := by
  apply ((ordinary (Space ι)).complex.cls_zero (n+1) z).mp
  have h := congrArg ((linearMap e.symm).chain.map (n+1)) k
  rw [Assembly.ChainMap.map_cls,map_zero] at h
  have r := compression (E:=Space ι) l ((ordinary (Space ι)).complex.cls (n+1) z)
  refine r.symm.trans (Eq.trans ?_ h)
  rw [Assembly.ChainMap.map_cls]
  exact congrArg ((ordinary (Space ι)).complex.cls (n+1))
    (Subtype.ext (Placement.Linear.linear_restore e
      ((linearMap (homothety (Space ι) l)).linear z.val)).symm)

include e in
theorem bound (P : ∀ U : Type, Receipt.Prior ι U (D × H) (n+1))
    (g : B.Good r) (hr : 0<r) (v : Q.d=n+1)
    (h : B.compressedSeed (B.root ()) = Root.readAt (homothety (Space ι) l) z.val) :
    z.val ∈ (ordinary (Space ι)).complex.bounds (n+1) := by
  have low : Below (D × H) (n+1) := fun I => (P I).strip
  apply uncompress e l z
  rw [←single_value B e l z low]
  exact B.basic.root_zero P e g hr v (single B e l z)
    (single_represents B e l z h) (B.basic.ordinary_balanced low ())

include e in
theorem euclidean (d : n+1≤Fintype.card ι)
    (P : ∀ U : Type, Receipt.Prior ι U (D × H) (n+1)) :
    Subsingleton ((ordinary (Space ι)).complex.H (n+1)) := by
  apply Root.ordinary_reduction ι n d 1 1 zero_lt_one
  intro _ _ _ _ _ _ _ _ A y b _ g h
  exact bound A e _ y P g zero_lt_one b h

end HaefligerThurston.Finish
