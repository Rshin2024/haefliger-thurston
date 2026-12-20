import RapidGrid
import RapidAssemble

/-! Pairwise disjoint moderate charts suffice to realize the packed grid
in the genuine smooth group of the ambient space. -/
noncomputable section
namespace HaefligerThurston.Rapid
open HaefligerThurston.Local HaefligerThurston.Assembly
open HaefligerThurston.Summation HaefligerThurston.Slots
open Filter Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def patch (B : Layout (Diff E) E) (i : Index) := act (B.H i) '' B.region

structure Charts (B : Layout (Diff E) E) : Prop where
  closed : IsClosed B.region
  convex : Convex ℝ B.region
  bounded : ∃ r : ℝ, ∀ i, patch B i ⊆ closedBall (0:E) r
  disjoint : Pairwise (fun i j => Disjoint (patch B i) (patch B j))
  derivative : Controlled (fun i : Index => wt (i.1+i.2)) B.region B.H

lemma Fixes.image {g u : Diff E} {D : Set E} (h : Fixes D u) :
    Fixes (act g '' D) (g * u * g⁻¹) := by
  intro p hp
  exact h.conj g fun a => hp ⟨act g⁻¹ p,a,smul_inv_smul g p⟩

variable {B : Layout (Diff E) E} {x : Grid (Diff E)}

lemma Charts.separate (h : Charts B) :
    Smooth.separate (Prod.fst : Cell → ℕ) (patch B ∘ Prod.snd) :=
  fun _ _ e n => h.disjoint (fun v => n (Prod.ext e v))

lemma chart_supported (h : x ∈ arrays B.region) : B.Supported x :=
  fun ν i => (arrays_iff.mp h).2 (ν,i)

variable [ProperSpace E]

theorem Charts.realize (h : Charts B) (x : Grid (Diff E)) (hx : x ∈ arrays B.region) :
    ∃ y : ℕ → Diff E, tail y ∈ (scale E).K ∧ ∀ ν, B.Acts x ν (y ν) := by
  let g : Cell → Diff E := B.H ∘ Prod.snd
  let f := g * entries x * g⁻¹
  let U : Cell → Set E := patch B ∘ Prod.snd
  obtain ⟨d,fix⟩ := arrays_iff.mp hx
  have a : Both clock f := d.conjugate clock_nn h.closed h.convex fix
    (h.derivative.along Prod.snd inner)
  have b : ∀ z, Fixes (U z) (f z) := fun z => (fix z).image
  obtain ⟨r,hr⟩ := h.bounded
  obtain ⟨y,k,q⟩ := assemble growth clock_nn outer a h.separate b (fun z => hr z.2)
  refine ⟨y,scale_iff.mpr ⟨k,r,compact_range (fun z => hr _) q⟩,fun ν => ⟨?_,?_⟩⟩
  · intro i p hp
    have eq := q.chart (ν,i) (B.H i • p) ⟨p,hp,rfl⟩
    change y ν • B.H i • p =
      (B.H i * Slots.read x ν i * (B.H i)⁻¹) • B.H i • p at eq
    rwa [mul_smul,inv_smul_smul,mul_smul] at eq
  · intro p hp
    refine q.outside _ _ ?_
    rintro z _ ⟨v,hv,he⟩
    exact hp ⟨z.2,v,hv,he.symm⟩

def GridFactors (D D' : Set E) : Prop :=
  ∀ x ∈ arrays D, ∃ w : Word (arrays D'), SameEventually (val w).val x

def Charts.box (h : Charts B) {D : Set E} (e : D ⊆ B.region) (F : GridFactors D B.region) :
    Box (scale E) E where
  toLayout := B
  preserved := preserved
  L := arrays B.region
  small := arrays D
  includeSmall := arrays_mono e
  support _ := chart_supported
  cut := mask_mem
  minor := mask_mem
  extraction := pick_mem
  col := col_mem
  up := up_mem
  down := down_mem
  factor := F
  realize := h.realize

end HaefligerThurston.Rapid
