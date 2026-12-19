import FourierSlotRelocate
/-!
# All rectangular seam pairs pull back to previously protected torus walls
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

variable {σ : Localize.Label ι N} {F G : I→Point n→Equiv.Perm (Space ι)}

def Base (σ : Localize.Label ι N) := (σ.reserved:Set ι)
abbrev Ports (σ : Localize.Label ι N) := Room (Base σ)
def pieces (I : Type) (σ : Localize.Label ι N) := data I σ.walls (first σ) (Base σ)
def tests (I : Type) (σ : Localize.Label ι N) := (pieces I σ).seams
  (Free (Base σ)) Trivial (fun _ _ => 1)
def frame (σ : Localize.Label ι N) := chart (first σ) (Base σ)
def observation (σ : Localize.Label ι N) := act (first σ) (Base σ)


lemma represented (h : σ.Protected Set.univ) {i : I} {x v : Ports σ}
    (e : (x,v)∈tests I σ i) :
    ∃ y : Space ι, v=split (Base σ) y ∧
      ((frame σ).symm x,y)∈reserved σ.walls (Base σ) := by
  obtain ⟨j,m,hc,hv⟩ := e
  have u (c : Active σ.walls (first σ) (Base σ)) (r : ℤ) :
      radius (first σ) c.val j.val ≤
        |coord (first σ) ((frame σ).symm x) j.val+2*r-midpoint (first σ) c.val j.val| := by
    rw [←value _ (Base σ) _ j,←show frame σ=chart (first σ) (Base σ) from rfl,
      Equiv.apply_symm_apply]
    simpa only [mul_one,pieces,data] using hc c r
  obtain ⟨t,g,p⟩ := detected h j.property u
  refine ⟨edge (Base σ) j m,?_,to_deck (Base σ) j m,?_,(j.val,t),g,j.property,p⟩
  · rw [on_step]
    simp only [mul_one] at hv
    rw [hv]
    congr 1;exact Subsingleton.elim _ _
  intro k hk
  have e : k≠j.val := fun t => hk (t.symm ▸ j.property)
  simp [edge,e]

lemma seamed (h : σ.Protected Set.univ)
    (u : fit F (fun _ => reserved σ.walls (Base σ))) (t : ThinArray.Slit.Choice I n) :
    ThinArray.Paired (tests I σ) (fun i => observation σ (F i (t i))) := by
  obtain ⟨ε,hε,p⟩ := u
  let b := ‖(split (Base σ)).symm.toContinuousLinearMap‖
  have hb : 0≤b := norm_nonneg _
  refine ⟨ε/(b+1),by positivity,?_⟩
  filter_upwards [p] with i hi
  intro x v hx z hz
  obtain ⟨y,rfl,e⟩ := represented h hx
  apply step_fit
  apply hi _ _ _ e
  apply (distance _ _ z x).trans_lt
  exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (dist_nonneg (x:=z) (y:=x))).trans_lt ((lt_div_iff₀' (by positivity : 0<b+1)).mp hz)

abbrev Model (σ : Localize.Label ι N) (β : ThinArray.Weight I) :=
  (pieces I σ).model β (Free (Base σ)) Trivial (fun _ _ => 1)

lemma shows (h : σ.Protected Set.univ)
    (X : Array W (fun _ => reserved σ.walls (Base σ)) F) (t : Choice I n) :
    ∃ g : (Model σ β).val, Describes g.val (fun i z => observation σ (F i (t i)) z) := by
  obtain ⟨g,b⟩ := ThinArray.Slit.observe (joint (first σ) (Base σ) X.rapid) t
  have p : g∈ThinArray.periodic β (tests I σ) := by
    apply (raw_periodic _).mpr
    apply (seamed h X.seam t).congr
    filter_upwards [b] with i e
    exact Equiv.ext (fun z => (e z).symm)
  exact ⟨⟨_,p⟩,b⟩

end Boxes

end HaefligerThurston.Fourier.Slot
