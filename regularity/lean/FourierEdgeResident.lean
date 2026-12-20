import FourierEdgeFill
import FourierLightResident
/-!
# The relative version in which every triangle is the identity on the exterior
-/
noncomputable section
namespace HaefligerThurston.Fourier.Edge
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ} {g h : Lifts ι}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {E U V : Set (Graph.Ω ι)}

variable {p q : Point n→Actual ι} {u v : Point n→Lifts ι}
  {x y z : Graph.Chains ι}


open Tower.Light
namespace Solo

lemma own (h : Graph.Controlled d A u) (f : ∀ t, Fixed E (u t)) (ha : NN A)
    (hd : 0≤d) (hu : d≤1) (l : d*A 1≤1/2) :
    Resident E d (normalCost A) n (plot u) := by
  refine ⟨model (view u),?_,?_,rfl⟩
  · rw [sample];exact normalize h ha hd hu l
  · rw [sample];exact quiet f

lemma widen (a : Resident E d A n x) (h₁ : 0≤d) (h₂ : d≤δ) (e : A≤B)
    (b : NN B) (v : V⊆E) : Resident V δ B n x := by
  obtain ⟨F,q,w,rfl⟩ := a
  exact ⟨F,Localize.smooth_weaken q h₁ h₂ e b,w.restrict v,rfl⟩

def Fills (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (m : ℕ) (x : Graph.Chains ι) :=
  ∃ y, Terms (Resident E d A 2) m y ∧ Diagram.face (Graph.act ι) y=x

namespace Fills

lemma zero : Fills E d A m 0 := ⟨0,.empty,map_zero _⟩
lemma single (e : Resident E d A 2 y) (h : Diagram.face (Graph.act ι) y=x) :
    Fills E d A 1 x := ⟨_,.single e,h⟩

lemma add (h : Fills E d A m x) (t : Fills E d A k y) : Fills E d A (m+k) (x+y) := by
  obtain ⟨z,u,rfl⟩ := h
  obtain ⟨w,v,rfl⟩ := t
  exact ⟨_,u.add v,map_add _ _ _⟩

lemma sub (h : Fills E d A m x) (t : Fills E d A k y) : Fills E d A (m+k) (x-y) := by
  obtain ⟨z,u,rfl⟩ := h
  obtain ⟨w,v,rfl⟩ := t
  exact ⟨_,u.sub v,map_sub _ _ _⟩

lemma longer (h : Fills E d A m x) (e : m≤k) : Fills E d A k x := by
  obtain ⟨z,u,rfl⟩ := h
  exact ⟨_,u.enlarge e,rfl⟩

lemma extend (h : Fills E d A m x) (h₁ : 0≤d) (h₂ : d≤δ) (e : A≤B)
    (b : NN B) (v : V⊆E) : Fills V δ B m x := by
  obtain ⟨z,u,rfl⟩ := h
  exact ⟨_,u.relax (fun _ w => widen w h₁ h₂ e b v),rfl⟩

end Fills

def ControlledFill (V : Set (Graph.Ω ι)) (δ : ℝ) (K B : ℕ→ℝ) (M : ℕ) (z : Graph.Chains ι) :=
  ∃ C, NN C ∧ Through K C B δ ∧ Fills V δ C M z

lemma ControlledFill.add {K : ℕ→ℝ} {x y : Graph.Chains ι}
    (h : ControlledFill V δ K B n x) (u : Fills V d A m y)
    (hd : 0≤d) (e : d≤δ) :
    ControlledFill V δ K (B⊔A) (n+m) (x+y) := by
  obtain ⟨C,hc,p,a⟩ := h
  have q : NN (C⊔A) := fun i => (hc _).trans (le_max_left ..)
  refine ⟨C⊔A,q,?_,(a.extend (hd.trans e) le_rfl le_sup_left q Set.Subset.rfl).add
    (u.extend hd e le_sup_right q Set.Subset.rfl)⟩
  intro r h n hn
  rw [Pi.sup_apply,Pi.sup_apply,p _ h _ hn]

theorem relation [Nonempty ι] (l : Ready d A) (u : Small E d A g) (v : Small E d A h)
    (w : Small E d A (g*h)) :
    Fills E d (triCost A) 1 (edge g-edge (g*h)+edge h) := by
  have b : ∀ i, Bound d A (![1,h,g*h] i) :=
    triple (P:=Bound d A) (Bound.one l.lower l.nn) v.bound w.bound
  have f : ∀ i, Fixed E (![1,h,g*h] i) :=
    triple (P:=Fixed E) (Fixed.one _) v.region w.region
  exact Fills.single (own (affine_control b l.low)
    (fixed (fun i => (b i 1).trans l.low) f) (mix_nn _ l.nn) l.lower l.upper l.mix)
    (multiplication ((u.bound 1).trans l.low) ((v.bound 1).trans l.low)
      ((w.bound 1).trans l.low))

end Solo

end HaefligerThurston.Fourier.Edge
