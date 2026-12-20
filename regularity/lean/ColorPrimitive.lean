import ColorExterior

/-! A marked integral primitive for the entire colored coefficient,
obtained from the compact one-dimensional theorem. -/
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

def Fills (U : Set (Graph.Ω ι)) (δ : ℝ) (C : ℕ→ℝ) (M : ℕ)
    (l : List ι) (y : Bundle ι) :=
  ∃ z, Terms (Single U δ C 2) M z ∧ memberOf l z ∧ Diagram.face _ z = y

lemma Fills.larger (w : Fills E d A r l y) (a : V⊆E) (hd : 0≤d) (h : d≤δ)
    (b : A≤B) (nn : Edge.NN B) (e : r≤N) : Fills V δ B N l y := by
  obtain ⟨z,t,f,g⟩ := w
  exact ⟨z,(t.relax fun _ u => Single.weaken u a hd h b nn).enlarge e,f,g⟩

lemma centered {u : Graph.Chains ι} (w : Terms (Tower.Light.Resident U δ C 2) N u)
    (hd : 0≤δ) (nn : Edge.NN C) :
    Terms (Single U δ C 2) N (focus ι u) ∧ forget ι (focus ι u)=0 := by
  constructor
  · apply w.change
    rintro _ ⟨f,e,g,rfl⟩
    exact ⟨_,primary_good _ e g hd nn,focused _⟩
  · apply w.mem ((forget ι).ker.comap (focus ι))
    rintro _ ⟨f,e,g,rfl⟩
    rw [AddSubgroup.mem_comap,AddMonoidHom.mem_ker,focused,focus_kills _ (by decide)]

lemma linear {q : Graph.Chains ι} (h : Edge.Solo.Fills U δ C N q) (a : 0≤δ)
    (nn : Edge.NN C) (e : l≠[] → q=0) :
    Fills U δ C N l (focus ι q) := by
  by_cases b : l=[]
  · obtain ⟨x,t,rfl⟩ := h
    obtain ⟨w,g⟩ := centered t a nn
    exact ⟨_,w,⟨g,by simp [b]⟩,(Diagram.Morph.pass_face _ _).symm⟩
  rw [e b,map_zero]
  exact ⟨0,.empty,AddSubgroup.zero_mem (kernelAt l),map_zero _⟩

lemma merge {q u : Bundle ι} (g : Fills U δ C N l q)
    (v : Terms (Single U δ C 2) r u) (e : memberOf l u)
    (b : Diagram.face _ u = q-y) : Fills U δ C (N+r) l y := by
  obtain ⟨x,h,m,a⟩ := g
  exact ⟨_,h.sub v,AddSubgroup.sub_mem (kernelAt l) m e,by rw [map_sub,a,b,sub_sub_cancel]⟩

end HaefligerThurston.Sheets.Triangle
