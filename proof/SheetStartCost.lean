import SheetStartMarks

/-! Bounds for the exact input, first lift and first residual. -/
noncomputable section
namespace HaefligerThurston.Sheets
open Smooth Fourier Fourier.Graph Fourier.Graph.Color
open Refinement Refinement.Tuples Localize
open scoped Diagram Classical
variable {ι κ Λ X : Type} [Fintype ι] {n m j k r p t : ℕ}
    {A : ℕ → ℝ} {d : ℝ} {E : Set (Graph.Ω ι)}
    {F H : Palette ι κ (Fin (n+1))}
    {z : Cycle ι κ}
open Color.Source
variable {y : Bundle ι} {f h : Paint ι n}

variable {D : Gate ι p t} {V : Markers ι p} {l : List ι}

open Paths Wall Finsupp
variable {I : Type} {q : I → ℕ}
    {X₀ : Matrix (Diagram.shape (Graph.act ι)) q}
    {R : DiagramFilling (acting ι) p}

variable {C : Localize.Control D R} {v : Cut.Col ι R.Index (Bundle ι)}
    {s a b u w : ℕ}

variable {f₀ : ℕ → ℕ}

open Tower

def starter (p f : ℕ) := f*(2*2^(p+1))

lemma initial_cost (h : C.Pass k b f₀) (r : k<t) (n : ℕ) :
    Terms (term C 0 (k+1) (n+1+2*k) (p+1)) (starter p (f₀ (n+1)))
      (initial ι (stage C k) n) := by
  apply (h.terms (n+1)).map ((Cut.line []).comp (liftAt C k))
  rintro _ ⟨i,m,z,f,⟨a,g,u⟩,rfl⟩
  rw [AddMonoidHom.comp_apply,liftAt,applyAt_one,Cut.line_one]
  have d := lift_cost u r (by omega)
  exact unit_term (by simp [Cut.degree,f]) a g (Nat.zero_le _)
    (d.enlarge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega))))

lemma target_cost (h : C.Pass k b f₀) (e : Terms (Light.occupant D) b R.value)
    (w : 0<p) (k' a : ℕ) :
    Terms (term C 0 k' a p) b (destination R) := by
  rw [destination,target,Cut.line_one]
  apply unit_term (m:=p) (by simp [Cut.degree,R.bottom]) C.root
    (by rw [R.first];omega) (Nat.zero_le _)
  rw [R.first]
  exact (first_mark e w).1.relax (fun _ u => Saved.less u h.clean (Nat.zero_le _) (by omega))

def price0 (p k b : ℕ) (f P : ℕ → ℕ) (n : ℕ) :=
  starter p (f (n+1))*vPrice p (P (n+1+2*k))+b

variable [DecidableEq ι]

theorem defect_cost (h : C.Pass k b f₀) (r : k+2≤t)
    (e : Terms (Light.occupant D) b R.value) (w : 0<p) (n : ℕ) :
    Terms (term C 0 (k+2) (n+1+2*k+1) p)
      (price0 p k b f₀ C.price n) (defect (W ι) R.X ι (stage C k) (target R) n) := by
  have d := vertical_cost (initial_cost h (by omega) n) r le_rfl
  rw [initial,vert_line,List.length_nil,Refinement.sign_zero] at d
  rw [defect,map_sub]
  exact d.sub (target_cost h e w _ _)

end HaefligerThurston.Sheets
