import FourierSlotSupport
/-!
# Eventual compact support on every finite-slot representative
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



lemma compare (p : represent X F) (q : represent Y G) {U : ThinArray.Region β (Ports σ)}
    (v : Physical (X:=Model σ β) U X Y) :
    ∃ w : ThinArray.Witness β, ∃ r : ℝ, 0≤r ∧
      ∀ᶠ i in cofinite, ∀ t z, (F i).val t z≠(G i).val t z → frame σ z∈U.zone w r i := by
  obtain ⟨f,g,h,k,w,r,hr,hv⟩ := v
  refine ⟨w,r,hr,?_⟩
  filter_upwards [Represents.uniform p h,Represents.uniform q k,hv] with i hi hj u
  intro t z e
  by_contra a
  have b := u t _ a
  rw [←hi t,←hj t] at b
  change observation σ ((F i).val t) (frame σ z) =
    observation σ ((G i).val t) (frame σ z) at b
  rw [value_at,value_at] at b
  exact e ((frame σ).injective b)

lemma distance_small (p : represent X F) (h : 0<δ) : ∀ᶠ i in cofinite,
    ∀ t z, dist (frame σ ((F i).val t z)) (frame σ z) ≤ δ := by
  filter_upwards [tiny p h] with i e
  intro t z
  have u := e t (frame σ z)
  rwa [value_at,←dist_eq_norm] at u

lemma compact_mark (p : represent X F) (q : represent Y G) {i : ι} {v : assignment I σ}
    (e : ∃ s, Physical (X:=Model σ β) (((pieces I σ).layers (views i) v β).patch s).area X Y) :
    ∀ᶠ j in cofinite, FiniteSlot.Marked (rooms σ.walls (first σ) (Base σ)).total (F j) (G j) := by
  obtain ⟨s,h⟩ := e
  obtain ⟨w,r,hr,t⟩ := compare p q h
  let δ := (pieces I σ).floor * exp (-r)
  have hd : 0<δ := mul_pos (pieces I σ).positive (exp_pos _)
  filter_upwards [t,distance_small p (_root_.half_pos hd)] with j u b
  have a : Outside (region σ (r+1+δ/2) (δ/2)) (F j).val (G j).val := by
    intro x t e r'
    have h := (pieces I σ).inner (views i) v (room_bound I σ) (room_center i)
      s w hr j (u t x e)
    exact translate_inner (show frame σ x∈inner σ (r+1) δ from ⟨h.1,h.2.1⟩) (b r' x)
  have g := a.marked (F j).valid (G j).valid (region_compact ..)
    (region_subset (_root_.half_pos hd))
  rwa [FiniteSlot.Plot.normalized,FiniteSlot.Plot.normalized] at g

end Boxes

end HaefligerThurston.Fourier.Slot
