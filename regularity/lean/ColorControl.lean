import ColorPrimitive

/-! Uniform conditional high estimates for all colored edge
coefficients. Only one derivative cap is needed per requested order. -/
noncomputable section
namespace HaefligerThurston.Sheets.Triangle
open Smooth Fourier Fourier.Graph Fourier.Graph.Color AffinePlot
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A B : ℕ → ℝ} {d ε : ℝ} {E U V : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))} {f g : Paint ι 1}
    {z : Cycle ι κ} {y : Bundle ι}
open Color.Source
variable {M : Type} [AddCommGroup M] {w : RawEdge ι}
variable {K C : ℕ→ℝ} {δ : ℝ} {l : List ι} {N : ℕ}


def Controlled (U : Set (Graph.Ω ι)) (δ : ℝ) (K B : ℕ → ℝ)
    (m : ℕ) (l : List ι) (y : Bundle ι) :=
  ∃ C, Edge.NN C ∧ Edge.Through K C B δ ∧ Fills U δ C m l y

def tariff (r N : ℕ) := r*2*N + r*2

variable [Nonempty ι]

lemma on_list (a : Ready ε d A) (u : Edge.Margin ε E V)
    (v : U ⊆ V) (q : Terms (member E d A 1) (r*2) (Source.unpack ι _ y))
    (h : y∈Diagram.Grid.genuine (base ι (Set ι))) (w : memberOf l y)
    (hd : d ≤ δ) (b : Edge.Budget K B)
    (f : ∀ z, Tower.Light.Resident V d (smallCost A) 1 z → Edge.Solo.ControlledFill U δ K B N z) :
    Controlled U δ K (B⊔triangleCost A) (tariff r N) l y := by
  have low := a.low.trans hd
  obtain ⟨g,e⟩ := listed a u q
  obtain ⟨i,j,k⟩ := split_edge h q w
  obtain ⟨C,nn,t,r⟩ := Edge.Solo.list b low f e
  have a' := nn.sup (triangleCost A)
  refine ⟨_,a',?_,?_⟩
  · intro n e m l
    rw [Pi.sup_apply,Pi.sup_apply,t _ e _ l]
  · exact merge ((linear r low nn k).larger Set.Subset.rfl low le_rfl le_sup_left a' le_rfl)
      (g.relax (fun _ h => Single.weaken h v a.low hd le_sup_right a')) i j

lemma one_slot {D : Gate ι p t} {L : Markers ι p} (e : k<t)
    (a : Ready (tolerance p t) (D.bound j (k+1)) (D.high (k+1)))
    (h : Terms (Eligible D k j L 1) r y) (w : memberOf l y)
    (hd : D.bound j (k+1) ≤ δ) (b : Edge.Budget K B)
    (f : ∀ z, Tower.Light.Resident (protect L (tolerance p t) (k+2)) (D.bound j (k+1))
      (smallCost (D.high (k+1))) 1 z →
      Edge.Solo.ControlledFill (protect L (tolerance p t) (k+3)) δ K B N z) :
    Controlled (protect L (tolerance p t) (k+3)) δ K (B⊔triangleCost (D.high (k+1)))
      (tariff r N) l y := by
  have q := Color.unpack h e (by omega)
  rw [pow_one] at q
  exact on_list a (Edge.allowed Set.Subset.rfl (k+1) _)
    (protect_mono (tolerance_pos ..).le Set.Subset.rfl (Nat.le_succ _)) q (tight h) w hd b f

end HaefligerThurston.Sheets.Triangle
