import FourierSlotCells
/-!
# A common positive margin in the cell geometry for all compressed source terms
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


omit [Fintype ι] in
lemma shrink (h : ∀ i∈R, z i∈Set.Icc (a i+band N/4) (a i+1-band N/4))
    (u : ∀ p : Probe M R, z p.val.1∈
      Set.Icc (bottom c p+band N/4) (bottom c p+1-band N/4)) :
    z∈cell a (width N) c := by
  have q := width_bound N
  constructor
  · intro i hi
    exact ⟨(add_lt_add_right q (a i)).trans_le (h i hi).1,
      (h i hi).2.trans_lt (sub_lt_sub_left q _)⟩
  · intro p
    exact ⟨(add_lt_add_right q _).trans_le (u p).1,
      (u p).2.trans_lt (sub_lt_sub_left q _)⟩

lemma endpoints (h : ∀ i∈R, z i∈Set.Icc (a i+band N/4) (a i+1-band N/4))
    (u : ∀ p : Probe M R, z p.val.1∈
      Set.Icc (bottom c p+band N/4) (bottom c p+1-band N/4)) (e : i∈R) :
    left a c i+width N≤z i ∧ z i≤right a c i-width N := by
  have w : band N/4=width N+width N := by unfold width;ring
  constructor
  · rcases eq_left a c i with v|⟨p,rfl,v⟩
    · linarith [(h i e).1]
    linarith [(u p).1]
  rcases eq_right a c i with v|⟨p,rfl,v⟩
  · linarith [(h i e).2]
  linarith [(u p).2]

theorem roomy (ha : ∀ i, a i∈Set.Ioc (-1:ℝ) 0) (h : Within M a R z) :
    ∃ c : Active M a R, ∀ i∈R,
      |coord a z i-midpoint a c.val i|+band N/4≤radius a c.val i := by
  obtain ⟨c,e,u⟩ := selected ha h
  refine ⟨⟨c,z,shrink e u⟩,fun i hi => ?_⟩
  have l := endpoints e u hi
  have w : band N/4=width N+width N := by unfold width;ring
  dsimp only
  rw [←le_sub_iff_add_le,abs_le,coord,midpoint,radius]
  constructor <;> linarith [l.1,l.2]

variable {σ : Localize.Label ι N}

omit [Fintype ι] in
lemma middle (o : Cuts N) (t : ℤ) (i : ι) :
    band N/4 ≤ |first σ i+band N-Graph.center N o-t| := by
  have a := (spaced N).pos
  have b := (spaced N).small
  by_cases e : σ.first i=o
  · rw [first,Function.comp_apply,e]
    rcases lt_or_ge t 1 with v|v
    · have w : (t:ℝ)≤0 := by exact_mod_cast (show t≤0 by omega)
      exact le_trans (by linarith) (le_abs_self _)
    have w : (1:ℝ)≤t := by exact_mod_cast v
    exact le_trans (by linarith) (neg_le_abs _)
  · have w := (spaced N).apart _ _ e (-t)
    rw [Int.cast_neg] at w
    rw [first,Function.comp_apply]
    have r := abs_add_le (Graph.center N (σ.first i)+band N-Graph.center N o-t) (-band N)
    rw [show Graph.center N (σ.first i)+band N-Graph.center N o-t+ -band N =
        Graph.center N (σ.first i)-Graph.center N o + -(t:ℝ) by ring,abs_neg,abs_of_pos a] at r
    linarith

omit [Fintype ι] in
theorem occupied (σ : Localize.Label ι N) :
    ∃ x : Space ι, Within σ.walls (first σ) (σ.reserved:Set ι) x := by
  refine ⟨WithLp.toLp 2 (fun i => first σ i+band N),?_,?_⟩
  · intro i _
    change first σ i+band N∈Set.Icc _ _
    constructor <;> linarith [(spaced N).small,(spaced N).pos]
  · intro i _ _ t
    exact middle (σ:=σ) _ _ _

end Boxes

end HaefligerThurston.Fourier.Slot
