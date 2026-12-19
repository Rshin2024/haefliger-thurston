import FourierEdgeItem
/-!
# Marked lists of actual triangles, with common support and one derivative envelope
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



def view (u : Point n→Lifts ι) := fun t => (torus ι).ρ (u t)
def plot (u : Point n→Lifts ι) := item (view u)

lemma plot_right (u : Point n→Lifts ι) (g : Lifts ι) :
    plot (fun t => u t*g)=plot u := by
  unfold plot view
  simp only [map_mul]
  exact translated _ _

lemma plot_constant (g : Lifts ι) (e : 0<n) : plot (fun _:Point n => g) = 0 :=
  constant _ e

lemma plot_boundary (u : Point 2→Lifts ι) :
    Diagram.face _ (plot u)=plot (u ∘ side 1 2) - plot (u ∘ side 0 2) + plot (u ∘ side 0 1) :=
  boundary _

def normalCost (A : ℕ→ℝ) := Graph.mulCost A (fee A)
lemma normal_nn (h : NN A) : NN (normalCost A) := Graph.mul_nn h (fee_nn h)

lemma normalize (h : Graph.Controlled d A u) (ha : NN A)
    (hd : 0≤d) (hu : d≤1) (l : d*A 1 ≤ 1/2) :
    Graph.Smooth d (normalCost A) (Graph.normalizeAt (view u)) :=
  ⟨_,Graph.normalize_projects (g:=u) (fun _ => rfl),
    h.normalize (h.inverse ha hd hu l) (fee_nn ha) hu⟩

lemma mark (a : Graph.Smooth d A (Graph.normalizeAt p))
    (b : Graph.Smooth d A (Graph.normalizeAt q))
    (e : Graph.Same E p q) :
    Graph.Marked E d A n (item p-item q) :=
  ⟨model p,model q,⟨by rw [sample];exact a,by rw [sample];exact b,
    by rw [sample,sample];exact e⟩,rfl⟩

lemma fixed_value (h : Fixed E g) {x : Graph.Ω ι} (hx : x∈E) :
    ((torus ι).ρ g).val x=x := by
  obtain ⟨z,rfl⟩ := (project_quotient ι).surjective x
  exact (descend_project g z).trans (congrArg _ (h z hx))

lemma relative (u : Point n→Lifts ι) (s t : Point n) (x : Space ι) :
    Graph.travel (view u) s t (project x)=project (action (u s*(u t)⁻¹) x) := by
  rw [Graph.travel,view,view,←map_inv,←map_mul]
  exact descend_project _ _

lemma quiet (h : ∀ t, Fixed E (u t)) :
    Graph.Same E (view u) (fun _ => 1) := by
  intro x hx s t
  obtain ⟨y,rfl⟩ := (project_quotient ι).surjective x
  rw [relative,((h s).mul (h t).inv) _ hx]
  rfl

lemma own (e : 0<n) (h : Graph.Controlled d A u) (f : ∀ t, Fixed E (u t)) (ha : NN A)
    (hd : 0≤d) (hu : d≤1) (l : d*A 1 ≤ 1/2) :
    Graph.Marked E d (normalCost A) n (plot u) := by
  have b : Graph.Smooth d (normalCost A) (Graph.normalizeAt
      (fun _ : Point n => (1:Actual ι))) := by
    rw [show Graph.normalizeAt (fun _:Point n => (1:Actual ι))=fun _ => 1 by funext t;exact mul_inv_cancel _]
    exact Localize.unit_smooth hd (normal_nn ha)
  have t := mark (normalize h ha hd hu l) b (quiet f)
  rw [constant _ e,sub_zero] at t
  exact t

def Fills (E : Set (Graph.Ω ι)) (d : ℝ) (A : ℕ→ℝ) (m : ℕ) (x : Graph.Chains ι) :=
  ∃ y, Terms (Graph.Marked E d A 2) m y ∧ Diagram.face (Graph.act ι) y=x

namespace Fills

lemma zero : Fills E d A m 0 := ⟨0,.empty,map_zero _⟩
lemma single (e : Graph.Marked E d A 2 y) (h : Diagram.face (Graph.act ι) y=x) :
    Fills E d A 1 x := ⟨_,.single e,h⟩

lemma neg (h : Fills E d A m x) : Fills E d A m (-x) := by
  obtain ⟨z,u,rfl⟩ := h
  exact ⟨_,u.neg,map_neg _ _⟩

lemma add (h : Fills E d A m x) (t : Fills E d A k y) : Fills E d A (m+k) (x+y) := by
  obtain ⟨z,u,rfl⟩ := h
  obtain ⟨w,v,rfl⟩ := t
  exact ⟨_,u.add v,map_add _ _ _⟩

lemma sub (h : Fills E d A m x) (t : Fills E d A k y) : Fills E d A (m+k) (x-y) :=
  by rw [sub_eq_add_neg]; exact h.add t.neg

lemma longer (h : Fills E d A m x) (e : m≤k) : Fills E d A k x := by
  obtain ⟨z,u,rfl⟩ := h
  exact ⟨_,u.enlarge e,rfl⟩

lemma extend (h : Fills E d A m x) (h₁ : 0≤d) (h₂ : d≤δ) (e : A≤B)
    (b : NN B) (v : V⊆E) : Fills V δ B m x := by
  obtain ⟨z,u,rfl⟩ := h
  exact ⟨_,u.relax (fun _ w => Localize.marked_weaken w v h₁ h₂ e b),rfl⟩

end Fills

end HaefligerThurston.Fourier.Edge
