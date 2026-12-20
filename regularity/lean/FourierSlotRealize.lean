import FourierSlotCollar
/-!
# The finite and tail observations of the unwrapped colors with the same parameters
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open Graph Graph.Color
open ThinArray ThinArray.Slit
variable {I κ : Type} {N j : ℕ} {D : Localize.Gate ι N b}
    {w : (ι→ℤ)→κ} {a : ι→ℝ} {F : Palette ι κ (Fin (n+1))}
    {M : Localize.Markers ι N} {z : Space ι} {v : Deck ι}
    {E : Set (Graph.Ω ι)}


variable {a₀ : Weight I} {W : Witness a₀} {s : I→ℝ} {K : I→ℕ}
    {L : I→Localize.Markers ι N} {G : I→Palette ι κ (Fin (n+1))}
    {q : I→ι→ℝ} {Y : ∀ i, Wrapped (q i) w (s i) B (G i)}

def good (b : ℕ) (L : I→Localize.Markers ι N) (K : I→ℕ) (s : I→ℝ)
    (A : ℕ→ℝ) (G : I→Palette ι κ (Fin (n+1))) :=
  ∀ i, Color.Good (Localize.protect (L i) (Localize.tolerance N b) (K i)) (s i) A (G i)

lemma fits (g : good b L K s A G) (e : ∀ i, K i≤b)
    (h : ∀ i,s i*A 1≤1/4) :
    fit (fun i => (Y i).perm) (fun i => seams (L i)) := by
  refine ⟨band N/4,div_pos (spaced _).pos (by norm_num),Eventually.of_forall ?_⟩
  intro i t p u hu z hz
  rw [dist_eq_norm] at hz
  exact periodic (g i) (h i) (margin (v:=⟨u,hu.1⟩) hu (e i) hz.le) t ⟨u,hu.1⟩

variable [Nonempty ι]

theorem realize (g : good b L K s A G) (e : ∀ i, K i≤b)
    (h : ∀ i,s i*A 1≤band N/8) (hs : Assembly.Rates.Rapid W.val s)
    (p : ∀ i,0≤s i) (hb : ∀ r,0≤B r) (l : ∀ i,s i*B 1≤1/2) :
    ∃ u : Array W (fun i => seams (L i)) (fun i => (Y i).perm),
      (∀ i z v, (z,v)∈seams (L i) →
        FiniteSlot.Align (u.plot i).val (u.plot i).val z (z+v)) ∧
      ∀ t : Choice I n, Describes (u.label.val t).val (fun i z => (u.plot i).val (t i) z) := by
  have u := mk (F:=fun i => (Y i).perm) (fun i => (Y i).ext) hb hs p l
    (fits g e (fun i => by linarith [h i,(spaced N).small]))
  exact ⟨u,fun i z v hv =>
    (align (U:=Y i) (g i) (h i) (e i) (z:=z) (v:=⟨v,hv.1⟩) hv).shift _ _,u.based⟩

omit [Nonempty ι] in
lemma normalize_pull {w : (ι→ℤ)→κ} {s : Fin (m+1)→Fin (n+1)}
    {x : Wrapped a w d B F} {y : Wrapped a w δ C (F.pull s)}
    (hx : FiniteSlot.Valid x.perm) (hy : FiniteSlot.Valid y.perm)
    (g : Color.Good E d A F) (h : Sheet.seam a ρ⊆E)
    (low : d*A 1≤1/8) (r : d*A 1≤ρ) :
    (FiniteSlot.Plot.normalize x.perm hx).pull (corner ∘ s) =
      FiniteSlot.Plot.normalize y.perm hy := by
  rw [FiniteSlot.Plot.pull_normalize]
  apply FiniteSlot.Plot.normalize_eq
  refine ⟨x.perm (bary (corner ∘ s) (corner 0)),fun t => ?_⟩
  exact Equiv.ext (fun z => (x.face s y g h low r t z).symm)


end HaefligerThurston.Fourier.Slot
