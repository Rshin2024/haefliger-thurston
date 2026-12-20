import FourierSlotPeriodic
/-!
# Every compact tail bound converts into a genuine compact subset of the finite room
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
variable {N : ℕ} {M : Localize.Markers ι N} {R : Set ι} {a : ι→ℝ} {z : Space ι}

namespace Boxes

variable {i : ι} {c : Code M R}
open ThinArray.Slit

open ThinArray.Internal.Comparison (Trivial)
variable [DecidableEq ι] {I : Type} {u : Direction I R} {β : ThinArray.Weight I}
   {W : ThinArray.Witness β}

variable {σ : Localize.Label ι N}
    {F G : I→FiniteSlot.Plot (Space ι) n}
    {X Y : (Model σ β).Plot n}



omit [DecidableEq ι] in
lemma window (a : ι→ℝ) (c : Code M R) (h : ∀ i∈R,left a c i<z i ∧ z i<right a c i) :
    z∈cell a (width N) c := by
  constructor
  · intro i u
    exact ⟨(initial a c i).1.trans_lt (h _ u).1,(h _ u).2.trans_le (initial a c i).2⟩
  intro p
  have e := bounds a c (p:=p) rfl
  exact ⟨e.1.trans_lt (h _ p.property.2).1,(h _ p.property.2).2.trans_le e.2⟩

abbrev Key (σ : Localize.Label ι N) := Active σ.walls (first σ) (Base σ)
def inner (σ : Localize.Label ι N) (T δ : ℝ) : Set (Ports σ) :=
  {z | ‖z‖≤T ∧ ∃ k : Key σ, ∀ j : Base σ,
    |z.2.1 j-midpoint (first σ) k.val j.val|+δ ≤ radius (first σ) k.val j.val}
def region (σ : Localize.Label ι N) (T δ : ℝ) := frame σ ⁻¹' inner σ T δ

variable {T : ℝ}

omit [DecidableEq ι] in
lemma inner_compact (σ : Localize.Label ι N) (T δ : ℝ) : IsCompact (inner σ T δ) := by
  apply (isCompact_closedBall (0:Ports σ) T).of_isClosed_subset
  · simp only [inner,Set.ofPred_and,Set.ofPred_exists,Set.ofPred_forall]
    apply (isClosed_le continuous_norm continuous_const).inter
    refine isClosed_iUnion_of_finite fun k => isClosed_iInter fun j => ?_
    exact isClosed_le (((((continuous_apply j).comp (continuous_fst.comp continuous_snd)).sub
        continuous_const).abs).add continuous_const) continuous_const
  exact fun _ h => mem_closedBall_zero_iff.mpr h.1

omit [DecidableEq ι] in
lemma region_compact (σ : Localize.Label ι N) (T δ : ℝ) : IsCompact (region σ T δ) := by
  rw [region,←Equiv.image_symm_eq_preimage]
  exact (inner_compact ..).image (continuous_rev _)

omit [DecidableEq ι] in
lemma region_subset (h : 0<δ) :
    region σ T δ ⊆ (rooms σ.walls (first σ) (Base σ)).total := by
  rintro z ⟨_,k,e⟩
  apply Set.mem_iUnion.mpr
  refine ⟨k,window _ _ ?_⟩
  intro i hi
  have x := e ⟨i,hi⟩
  rw [frame,value] at x
  exact (open_iff ..).mp (by linarith)

omit [DecidableEq ι] in
lemma translate_inner {x y : Ports σ} (e : x∈inner σ T δ) (h : dist y x≤δ/2) :
    y∈inner σ (T+δ/2) (δ/2) := by
  obtain ⟨a,k,b⟩ := e
  refine ⟨by linarith [norm_le_norm_sub_add y x,show ‖y-x‖≤δ/2 by rwa [←dist_eq_norm]],k,?_⟩
  intro j
  have q := (ThinArray.Sheet.coord_dist y x j).trans h
  have v := abs_sub_le (y.2.1 j) (x.2.1 j) (midpoint (first σ) k.val j.val)
  linarith [b j]

end Boxes

end HaefligerThurston.Fourier.Slot
