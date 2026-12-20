import PathsPieces

/-! Vertical vanishing and the signed value on a whole layer.
The classes of each pattern extend by zero to the common family of
all stations, and the sum over the patterns is finite. -/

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
open Placement.Linear (slots)
variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (P : ∀ U : Type, Receipt.Prior ι U F (n+1)) (e : Space ι ≃L[ℝ] ℝ × F)

include P in
theorem vertical_lower (h k : ℕ) (hk : k < n+1) : Subsingleton ((s.V h).H k) := by
  apply ((s.V h).vanishes k).mpr
  rintro x ⟨hx,dx⟩
  have a (c : Pattern ι Q.d) :
      ∃ y ∈ (s.group h c).chain (k+1), (s.group h c).d y=B.restrict h c x := by
    apply (s.group h c).fill k (Receipt.lower (P _) _ _ hk) (hx c)
    change B.restrict h c ((s.V h).d x) = _
    rw [show (s.V h).d x=0 from dx,map_zero]
  choose f b v using a
  refine ⟨B.collect h f,?_,?_⟩
  · intro c
    rw [B.restrict_collect];exact b c
  apply B.restrict_ext h
  intro c
  change (s.group h c).d (B.restrict h c (B.collect h f))=_
  rw [B.restrict_collect,v]

include P in
theorem vanishing : Collapse.Lower B.height s.V (n+1) :=
  Collapse.lower_of_vanishing (s.vertical_lower P)

def pieceValue (h : ℕ) (c : Pattern ι Q.d) :
    (s.group h c).H (n+1) →+ (slots s.weight ℝ F).Q.H (n+1) :=
  (((s.pieceRelabel h c).projected ℝ F).map (n+1)).comp
    (Receipt.signed (P _) (B.sheet h c).stage (s.pieceWeight h c) e)

def component (h : ℕ) (c : Pattern ι Q.d) :
    (s.V h).H (n+1) →+ (slots s.weight ℝ F).Q.H (n+1) :=
  (s.pieceValue P e h c).comp ((s.project h c).map (n+1))

lemma component_cls (h : ℕ) (c : Pattern ι Q.d) (x : (s.V h).cycles (n+1)) :
    s.component P e h c ((s.V h).cls (n+1) x) =
      ((s.pieceRelabel h c).projected ℝ F).map (n+1)
        (Receipt.signed (P _) (B.sheet h c).stage (s.pieceWeight h c) e
          ((s.group h c).cls (n+1) ((s.project h c).cyc (n+1) x))) := by
  rw [component,AddMonoidHom.comp_apply,Assembly.ChainMap.map_cls];rfl

lemma component_zero (h : ℕ) (c : Pattern ι Q.d) (x : (s.V h).cycles (n+1))
    (a : B.restrict h c x.val=0) : s.component P e h c ((s.V h).cls (n+1) x)=0 := by
  have v : (s.project h c).cyc (n+1) x=0 := Subtype.ext a
  rw [component,AddMonoidHom.comp_apply,Assembly.ChainMap.map_cls,v,map_zero,map_zero]

lemma component_marked (h : ℕ) (c : Pattern ι Q.d) (x : (s.V h).H (n+1))
    (a : c.flags.Nonempty) : s.component P e h c x=0 := by
  obtain ⟨j,b⟩ := a
  let v : (B.sheet h c).stage.selectedAxis := ⟨j,b⟩
  have z : (s.project h c).map (n+1) x=0 :=
    (Receipt.selected (P _) _ _ v le_rfl).elim _ _
  rw [component,AddMonoidHom.comp_apply,z,map_zero]

variable [Fintype (Pattern ι Q.d)]

def valuation (h : ℕ) :
    (s.V h).H (n+1) →+ (slots s.weight ℝ F).Q.H (n+1) :=
  ∑ c, s.component P e h c

lemma valuation_apply (h : ℕ) (x : (s.V h).H (n+1)) :
    s.valuation P e h x = ∑ c, s.component P e h c x :=
  AddMonoidHom.finsetSum_apply _ _ _

theorem valuation_at (h : ℕ) (c : Pattern ι Q.d) (x : (s.V h).cycles (n+1))
    (a : ∀ d : Slice B.height h, B.pattern d.val≠c → x.val d=0) :
    s.valuation P e h ((s.V h).cls (n+1) x) =
      s.pieceValue P e h c ((s.group h c).cls (n+1) ((s.project h c).cyc (n+1) x)) := by
  rw [s.valuation_apply,Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · rw [component,AddMonoidHom.comp_apply,Assembly.ChainMap.map_cls]
  intro b _ ne
  apply s.component_zero
  exact funext fun i => a (B.into h b i) (fun g => ne (i.property.2.symm.trans g))

end HaefligerThurston.Paths.Batch.Scale
