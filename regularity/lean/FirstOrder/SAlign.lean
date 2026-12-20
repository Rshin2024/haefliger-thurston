import FirstOrder.SValue
import FirstOrder.APut
import FirstOrder.AFitsMono
import FirstOrder.LCompare

/-! Extending a list by idle columns preserves its value when the retained charts agree. -/

noncomputable section
namespace HTFirst.S
open FiniteTransport FiniteOrderTools.Placement.Linear

private theorem copy_identity {n : ℕ} {J : Type}
    (hf : ∀ j : J, (some ⁻¹' {some j}).Finite) (z : (X n J).A) :
    (copySome n some hf).linear z = z := by
  refine Model.on_gen (M := X n J) (f := (copySome n some hf).linear)
    (g := AddMonoidHom.id _) z ?_
  intro k x
  rw [Model.Map.linear_gen]
  rfl

theorem Input.align {n p : ℕ} {I T D : Type} {Q : I × D → ℝ}
    (X0 : Input n p I D Q) (L : A.Place n I T) (e : D ↪ T)
    (ha : ∀ i t, L.active i t) (hc : ∀ s, Q s ≤ L.P (s.1, e s.2))
    (u : Site n I D) (hu : Safe Q u)
    (hcen : ∀ s, u.c s = L.c s.1 (e s.2)) (hl : ∀ s, u.l s = L.l s.1 (e s.2)) :
    X0.value u = val (p := p) (A.pack L ((put n I e).linear X0.z)) := by
  have hfit : X0.z ∈ A.Fits (n := n) (L.restrict e).P := A.fits_mono hc X0.fit
  rw [X0.value_safe hu, A.pack_put L e hfit, val_eq]
  have hf (s : I × D) : (some ⁻¹' {some s}).Finite :=
    (Set.finite_singleton s).subset fun _ h => Option.some.inj h
  have heq (i : I) (d : D) (y : E n) :
      L.c i (e d) + L.l i (e d) • y = u.c (i,d) + u.l (i,d) • y := by
    rw [hcen, hl]
  have M : Local.Match (Local.Actor.id n I) (L.restrict e) (hu.place X0.hQ) some some Q := by
    constructor
    · intro i d s hs
      obtain rfl := Option.some.inj hs
      exact hc (i,d)
    · intro i d s hs
      obtain rfl := Option.some.inj hs
      exact le_rfl
    · intro i d s _ hs
      exact ⟨d, trivial, hs, fun y _ => heq i d y⟩
    · intro i d s _ hs
      exact ⟨d, ha i (e d), hs, fun y _ => heq i d y⟩
  have h := M.compare hf hf (p := p) ⟨X0.z, X0.cyc⟩ X0.fit
  simpa only [copy_identity] using h

end HTFirst.S
