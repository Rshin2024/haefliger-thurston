import PathsEdges
import DevelopmentLayout

/-!
# The concrete endpoint of the horizontal reduction

The cycle is the compressed input itself, evaluated on the
height-zero slice. It has an allowed physical primitive on the full
carrier. Only the vertical prior and the matching comparison are
needed to annihilate its valuation.
-/

noncomputable section
namespace HaefligerThurston.Paths.Batch.Scale
open Fourier Fourier.Tower Smooth Sheets Filter
open Fourier.Vertical (Pattern Screen)
open Collapse (Slice)
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I U : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a r n : ℕ} {R : Gauge.Rates}
  {B : Batch τ L t R m a I} (s : B.Scale)
variable {G : Type} [AddCommGroup G] {p : ℕ} (g : B.Good r)
  (φ₀ : (s.V 0).H p →+ G) (φ₁ : (s.V 1).H p →+ G)
variable (hr : 0<r) (d : Q.d=p)

include g hr d in
theorem initial_cycle :
    Collapse.take B.height 0 B.compressedSeed ∈ (s.V 0).cycles p := by
  have z : B.compressed ∈ Collapse.total B.height s.V (p+1) := by
    rw [←d];exact s.compressed_grade g hr
  have e := s.total_down g z
  have a := s.total_square g (s.total_valid z)
  rw [s.compressed_total g hr] at e a
  refine ⟨e.2 0,?_⟩
  funext i
  rw [s.pointwise,Collapse.take_apply]
  have v := s.total_diagonal g B.compressedSeed i.val
    (fun j hj => B.compressedSeed_zero j (i.property ▸ hj))
  rw [a,i.property,Refinement.sign_zero] at v
  exact v.symm

def initialCycle : (s.V 0).cycles p :=
  ⟨_,s.initial_cycle g hr d⟩

lemma initial_val (i : Slice B.height 0) :
    (s.initialCycle g hr d).val i=B.compressedSeed i.val := rfl

theorem kill_initial (low : Collapse.Lower B.height s.V p)
    (h : s.Matched g φ₀ φ₁) (a : s.NoMarked φ₁) :
    φ₀ ((s.V 0).cls p (s.initialCycle g hr d))=0 := by
  apply (s.physical_layout g p).kill low φ₀ (s.matched_edges g φ₀ φ₁ h a) _
    (z:=B.compressed)
  · rw [←d];exact s.compressed_grade g hr
  exact s.compressed_at_zero g hr

open Placement.Linear (slots)
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (P : ∀ U : Type, Receipt.Prior ι U F (n+1)) (e : Space ι ≃L[ℝ] ℝ × F)
variable [Fintype (Pattern ι Q.d)]

theorem unmarked : s.NoMarked (s.valuation P e 1) := s.mask_marked P e

theorem unmarked_comp (ω : (slots s.weight ℝ F).Q.H (n+1) →+ G) :
    s.NoMarked (ω.comp (s.valuation P e 1)) := by
  intro z T h
  change ω ((s.maskFamily 1 (s.valuation P e 1) z).value T)=0
  rw [s.mask_marked P e z T h,map_zero]

theorem collapse (v : Q.d=n+1)
    (h : s.Matched g (s.valuation P e 0) (s.valuation P e 1)) :
    s.valuation P e 0 ((s.V 0).cls (n+1) (s.initialCycle g hr v))=0 :=
  s.kill_initial g _ _ hr v (s.vanishing P) h (s.unmarked P e)

theorem collapse_after (v : Q.d=n+1) (ω : (slots s.weight ℝ F).Q.H (n+1) →+ G)
    (h : s.Matched g (ω.comp (s.valuation P e 0)) (ω.comp (s.valuation P e 1))) :
    ω (s.valuation P e 0 ((s.V 0).cls (n+1) (s.initialCycle g hr v)))=0 :=
  s.kill_initial g _ _ hr v (s.vanishing P) h (s.unmarked_comp P e ω)

end HaefligerThurston.Paths.Batch.Scale
