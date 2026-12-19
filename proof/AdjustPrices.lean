import AdjustControl

/-! Lowering all height-p terms simultaneously with a polynomial
occurrence price and one more time level. -/
noncomputable section
namespace HaefligerThurston.Sheets.Adjust
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι I J X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d δ ε : ℝ} {D D' : Gate ι p t} {R : Gauge.Rates}
    {S : Set (Space ι)} 
    {F : Gauge.Plots ι X} {v : Fin (n+1) → X} {l : List ι}
    {y : Bundle ι}
open Wall Paths Finsupp
variable {Q : DiagramFilling (Sheets.W ι) p}
    {C : Localize.Control D Q} {J₀ : Q.Index → List ι}
    {f : ℕ → ℕ} {b a : ℕ} {i : Q.Index}

variable {w : Q.Index → Bundle ι}
namespace Repair
variable (u : Before C J₀ k b f) (g : Repair C J₀ k a f D' w)
include u g

variable [DecidableEq ι] [Nonempty ι] (h : Change D D' k B) (paid : k+4 ≤ t) (hp : 0<p)
include h paid hp

lemma individual (e : i ∈ live Q m) :
    Terms (Cut.entry Q.h (good C D' (k+4)) (p+1))
      (itemCost p a (sumWidth f m) (C.price m)) (correction Q w i) := by
  obtain ⟨b,c⟩ := live_iff.mp e
  have live₀ : i ∈ (Q.pieces (Q.stage i+1)).support := mem_support_iff.mpr b
  have ht := u.height live₀
  have act := (u.low live₀).1
  have r := price_le c f
  rw [itemCost]
  by_cases v : Q.h i=p
  · obtain ⟨e₀,_,g₀⟩ := g.rise i b v
    rw [corrected_high w g₀]
    apply Terms.enlarge _ (Nat.le_add_left ..)
    apply Terms.neg
    have t₀ := (C.row i act (by omega)).enlarge (C.mono c)
    have l := (e₀.enlarge (tariff_mono a r)).signed (Q.h i)
    apply t₀.binary l (Sheets.W ι).attach
    rintro _ ⟨j,m',z,eq,⟨v₁,c₁,n₁,w₁⟩,rfl⟩ y hy
    rw [Left.attach_single]
    have y' := Saved.action hy (show k+3<t by omega) (h.acts w₁) c₁.included n₁.2
      (by omega)
    apply y'.change (singleAddHom j)
    exact fun y e => ⟨j,m'+2,y,by omega,⟨v₁,by omega,e⟩,rfl⟩
  rw [corrected_low w (g.low i v)]
  apply Terms.enlarge _ (Nat.le_add_right ..)
  have f' := (u.extract (Q.stage i+1) i).enlarge r
  apply f'.change (singleAddHom i)
  exact fun y e => ⟨i,p+1-Q.h i,y,by omega,⟨act,by omega,h.weak (by omega) e⟩,rfl⟩

theorem all (m : ℕ) :
    Terms (Cut.entry Q.h (good C D' (k+4)) (p+1))
      (cost p a C.price f m) (corrected Q w m) :=
  (Cut.accumulate (live Q m) (fun _ e => g.individual u h paid hp e)).enlarge
    (Nat.mul_le_mul_right _ (size u m))

end Repair
end HaefligerThurston.Sheets.Adjust
