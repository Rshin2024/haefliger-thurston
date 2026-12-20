import FiniteDirect.StripHomology

/-! # A concrete lower bound on integral homology via finite combinations -/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip

def ManyCycles (X : Obj) (m : ℕ) : Prop :=
  ∃ z : (ℕ → Bool) → X.Ch (m+1), (∀ b, X.d m (z b) = 0) ∧
    ∀ (l : ℕ) (t : Fin l → (ℕ → Bool)), Function.Injective t →
      ∀ (a : Fin l → ℤ) (i : Fin l), a i ≠ 0 →
        ∀ w : X.Ch (m+2), X.d (m+1) w ≠ ∑ j, a j • z (t j)

theorem ManyCycles.retract {X Y : Obj} {m : ℕ} (h : ManyCycles X m)
    (f : Map X Y) (g : Map Y X) (e : ∀ k (x : X.simplex k), g.app (f.app x) = x) :
    ManyCycles Y m := by
  obtain ⟨z,hz,hi⟩ := h
  refine ⟨fun b => f.push _ (z b), ?_, ?_⟩
  · intro b
    rw [Map.d_push, hz, map_zero]
  have ret (c : X.Ch (m+1)) : g.push _ (f.push _ c) = c := by
    apply Obj.on_support ((g.push _).comp (f.push _)) LinearMap.id c
    intro x _
    rw [LinearMap.comp_apply,Map.push_gen,Map.push_gen,e,LinearMap.id_apply]
  intro l t ht a i ha w hw
  apply hi l t ht a i ha (g.push _ w)
  rw [Map.d_push, hw, map_sum]
  simp only [map_zsmul, ret]

end HTNegative.Reverse
