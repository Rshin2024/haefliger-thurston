import TransportCore.DiagramLeibniz

/-! Grading of parametrized chains and compatibility of vertex
evaluation with every part of the DGA. -/
noncomputable section
namespace FiniteOrderTools.Diagram
variable {X Y Z V : Type} {n m k : ℕ}

variable {G A : Type} [Monoid G] [Monoid A] {π : G →* A}

open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples


def ring (π : G →* A) : Wall.DGA (Chains π) where
  d := D π
  s := signRing π
  e := (augmentationMap G).comp (evaluate π)
  involutive := twice
  degree := parity_d
  Leibniz := Leibniz
  square := square
  even x := by
    change eps G (P π (parity π x)) = eps G (P π x)
    rw [projection_parity,twist_eps]
  kills x := by
    change eps G (P π (D π x)) = 0
    rw [←projection_d,eps_d]

def basic (π : G → A) (n : ℕ) (a : Chains π) :=
  ∃ (X : Type) (F : Family π X) (v : List X), v.length=n+1 ∧ a = draw F (simplex v)

def grade (π : G → A) (n : ℕ) : AddSubgroup (Chains π) :=
  AddSubgroup.closure {x | basic π n x}

lemma draw_grade (F : Family π X) {x : Normal X} (e : x ∈ level X n) :
    draw F x ∈ grade π n := by
  apply map_of_span _ e
  rintro _ ⟨v,b,_,rfl⟩
  exact AddSubgroup.subset_closure ⟨X,F,v,b,rfl⟩

lemma projection_grade {a : Chains π} (e : a ∈ grade π n) : P π a ∈ level G n := by
  apply map_of_span _ e
  rintro _ ⟨Y,F,v,b,rfl⟩
  rw [vertex_draw];exact induced_level _ (simplex_grade b)

lemma bottom {a : Chains π} (e : a ∈ grade π 0) : D π a = 0 := by
  apply AddMonoidHom.mem_ker.mp
  apply map_of_span (f:=AddMonoidHom.id _) _ e
  rintro _ ⟨Y,F,v,b,rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  rw [AddMonoidHom.id_apply,d_draw,d_bottom (simplex_grade b),map_zero]

lemma down {a : Chains π} (e : a ∈ grade π (n+1)) : D π a ∈ grade π n := by
  apply map_of_span _ e
  rintro _ ⟨Y,F,v,b,rfl⟩
  rw [d_draw]
  exact draw_grade _ (d_level (simplex_grade b))

lemma on_grade {a : Chains π} (e : a ∈ grade π n) :
    parity π a = sign _ n a := by
  apply eq_of_span _ e
  rintro _ ⟨Y,F,v,b,rfl⟩
  rw [parity_draw,twist_grade (simplex_grade b),sign_natural]

lemma product_grade {a b : Chains π} (e : a ∈ grade π n) (u : b ∈ grade π m) :
    a*b ∈ grade π (n+m) := by
  apply map_of_span (f:=rightMul π b) _ e
  rintro _ ⟨Y,F,v,w,rfl⟩
  apply map_of_span (f:=shuffle π (draw F (simplex v))) _ u
  rintro _ ⟨Z,H,t,k,rfl⟩
  rw [shuffle_draw]
  exact draw_grade _ (pair_level (simplex_grade w) (simplex_grade k))

end FiniteOrderTools.Diagram
