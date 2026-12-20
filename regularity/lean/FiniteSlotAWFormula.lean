import FiniteSlotAWKernel

/-!
# Chain contraction of the marked first factor against a reduced second
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Product
open Placement.Linear Placement.Linear.Model
open Relative

variable {M N L : Model} {A : Action M} {J : Type} {n p : ℕ}
  (F : Product M N L) {P : M.A →+ M.A}
  {Q : Equations A J} {B : Faces M}

lemma sweep_d_gen (P : M.A →+ M.A) (x : L.obj (n+1)) :
    F.sweep P (L.d (gen x)) =
      ∑ i : Fin (n+2), (-1:ℤ)^i.val •
        Relative.trace F.mix P (M.pull (F.first.f x) i.succAbove)
          (N.pull (F.second.f x) i.succAbove) := by
  rw [d_succ,map_sum]
  simp only [map_zsmul,F.sweep_gen,F.first.pull,F.second.pull]

lemma sweep_boundary_pair (C : Action N) (hp : Q.Primitive B (n+1) P)
    {x y : L.obj (n+1)} (h : F.same Q.compact (Test.exactly C) x y)
    (hx : F.first.f x ∈ B.label (n+1)) (hy : F.first.f y ∈ B.label (n+1)) :
    L.d (F.sweep P (gen x - gen y)) + F.sweep P (L.d (gen x - gen y)) =
      gen x - gen y - F.axis₁.linear (F.first.linear (gen x - gen y)) := by
  have e : F.second.f x = F.second.f y := h.2
  have t : L.d (F.sweep P (gen x - gen y)) + F.sweep P (L.d (gen x - gen y)) =
      F.mix.mixed (F.first.f x) (F.second.f x) - F.mix.mixed (F.first.f y) (F.second.f y) := by
    rw [map_sub (F.sweep P),F.sweep_gen,F.sweep_gen,map_sub L.d (gen x),map_sub (F.sweep P),
      F.sweep_d_gen,F.sweep_d_gen,e]
    exact Relative.trace_succ _ hp h.1 hx hy _
  rw [t,F.mixed_formula,F.mixed_formula,e,map_sub F.first.linear,Map.linear_gen,Map.linear_gen]
  simp only [red,map_sub]
  abel

theorem sweep_formula (C : Action N) (hp : Q.Primitive B (n+1) P)
    {z : L.A} (hz : z ∈ F.support B (n+1)) (h : z ∈ F.ker Q.compact (Test.exactly C) (n+1)) :
    L.d (F.sweep P z) + F.sweep P (L.d z) = z - F.axis₁.linear (F.first.linear z) := by
  have he := restrict_pairs (F.same_equiv Q.compact (Test.exactly C) _) hz h
  apply Refinement.eq_of_span (f:=L.d.comp (F.sweep P) + (F.sweep P).comp L.d)
    (g:=AddMonoidHom.id L.A - F.axis₁.linear.comp F.first.linear) _ he
  rintro _ ⟨x,y,⟨hx,hy,hxy⟩,rfl⟩
  exact F.sweep_boundary_pair C hp hxy hx hy

theorem sweep_exact (C : Action N) (hp : Q.Primitive B (n+1) P)
    {z : L.A} (hz : z ∈ F.support B (n+1)) (h : z ∈ F.ker Q.compact (Test.exactly C) (n+1))
    (hd : L.d z = 0) (he : F.first.linear z = 0) :
    L.d (F.sweep P z) = z := by
  have g := F.sweep_formula C hp hz h
  rwa [hd,he,map_zero,map_zero,sub_zero,add_zero] at g

end HaefligerThurston.FiniteSlot.Product
