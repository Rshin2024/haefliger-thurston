import FourierSlotBands
/-!
# Every translated wall in the strip comparison is covered by a protected torus collar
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


def touched (M : Localize.Markers ι N) (i : ι) (x : Space ι) :=
  ∃ t : Cuts N, (i,t)∈M ∧ project x∈collarAt i (Graph.center N t) (band N/4)

omit [Fintype ι] in
lemma apart {t : Cuts N} (e : ¬touched M i z) (h : (i,t)∈M) (r : ℤ) :
    band N/4 < |z i-Graph.center N t-r| := by
  by_contra! a
  exact e ⟨t,h,z i-r,circle_sub _ _,by rw [sub_right_comm];exact a⟩

variable {σ : Localize.Label ι N}

omit [Fintype ι] in
lemma rolled (h : σ.Protected Set.univ) (e : ¬touched σ.walls i z) :
    let r := ⌊z i-first σ i⌋
    z i-r∈Set.Icc (first σ i+band N/4) (first σ i+1-band N/4) := by
  let r := ⌊z i-first σ i⌋
  have u := apart e (h i trivial) r
  have v := apart e (h i trivial) (r+1)
  change band N/4 < |z i-first σ i-r| at u
  change band N/4 < |z i-first σ i-↑(r+1)| at v
  have q : (r:ℝ)≤z i-first σ i := Int.floor_le _
  have p : z i-first σ i<(r:ℝ)+1 := Int.lt_floor_add_one _
  rw [abs_of_nonneg (by linarith)] at u
  rw [Int.cast_add,Int.cast_one,abs_of_nonpos (by linarith)] at v
  change z i-r∈Set.Icc _ _
  constructor <;> linarith

theorem absent (h : σ.Protected Set.univ) (l : i∈σ.reserved)
    (e : ¬touched σ.walls i z) :
    ∃ c : Active σ.walls (first σ) (σ.reserved:Set ι), ∃ r : ℤ,
      |coord (first σ) z i+2*r-midpoint (first σ) c.val i|<
        radius (first σ) c.val i := by
  obtain ⟨x,g⟩ := occupied σ
  let r := ⌊z i-first σ i⌋
  let y := WithLp.toLp 2 (Function.update x.ofLp i (z i-r))
  have eq : y i=z i-r := by simp [y]
  have eq' (j) (w : j≠i) : y j=x j := by simp [y,w]
  have u : Within σ.walls (first σ) (σ.reserved:Set ι) y := by
    constructor
    · intro j hj
      by_cases w : j=i
      · subst j;rw [eq];exact rolled h e
      rw [eq' j w];exact g.1 j hj
    · rintro ⟨j,t⟩ hj v k
      by_cases w : j=i
      · subst j;dsimp only;rw [eq]
        have a := apart e hj (r+k)
        rw [Int.cast_add] at a
        exact le_trans a.le (le_of_eq (congrArg abs (by ring)))
      dsimp only
      rw [eq' j w];exact g.2 _ hj v _
  obtain ⟨c,t⟩ := roomy (primary σ) u
  refine ⟨c,-r,?_⟩
  have v := t i l
  rw [coord,eq] at v
  rw [coord,Int.cast_neg]
  rw [show 2*(z i-first σ i)-1+2*(-(r:ℝ))=2*(z i-r-first σ i)-1 by ring]
  linarith [(spaced N).pos]

theorem detected (h : σ.Protected Set.univ) (l : i∈σ.reserved)
    (e : ∀ c : Active σ.walls (first σ) (σ.reserved:Set ι), ∀ r : ℤ,
      radius (first σ) c.val i ≤ |coord (first σ) z i+2*r-midpoint (first σ) c.val i|) :
    touched σ.walls i z := by
  by_contra u
  obtain ⟨c,r,hc⟩ := absent h l u
  exact hc.not_ge (e c r)

end Boxes

end HaefligerThurston.Fourier.Slot
