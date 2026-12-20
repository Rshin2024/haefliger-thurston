import FirstOrder.SValue
import FirstOrder.LCompare
import TransportCore.AssemblyTrace

/-! The two endpoint selections of a track and a direct change of site. -/
noncomputable section
namespace HTFirst.S
open FiniteTransport FiniteOrderTools.Assembly FiniteOrderTools.Placement.Linear

theorem copySome_id_fin {J : Type} (u : J) :
    ((fun x : J => some x) ⁻¹' {some u}).Finite := by
  refine (Set.finite_singleton u).subset ?_
  intro x hx
  change some x = some u at hx
  exact Option.some.inj hx

theorem copySome_id (n : ℕ) {J : Type}
    (hf : ∀ u, ((fun x : J => some x) ⁻¹' {some u}).Finite)
    (z : (X n J).A) :
    (copySome n (fun x : J => some x) hf).linear z = z := by
  apply Model.on_gen (g := AddMonoidHom.id _)
  intro k x
  rw [Model.Map.linear_gen]
  rfl

variable {n p : ℕ} {I D : Type} {Q : I × D → ℝ}

namespace Track
variable (t : Track n I D Q) (X0 : Input n p I D Q)

/-- Select one occupied node above each original slot. -/
private theorem selected_value (j : I × D → ℕ) (hj : ∀ s, j s ≤ t.len s)
    (hu : Safe Q (⟨fun s => t.c s (j s), fun s => t.l s (j s)⟩ : Site n I D)) :
    t.value X0 (Route.last j) =
      X0.value ⟨fun s => t.c s (j s), fun s => t.l s (j s)⟩ := by
  have hp (i : I) (d : D) (k : ℕ) (u : I × D) :
      t.pick (Route.last j) (i,d,k) = some u ↔ k = j (i,d) ∧ (i,d) = u := by
    by_cases hk : k = j (i,d)
    · subst k
      simp [pick, Route.last, hj]
    · simp [pick, Route.last, hk]
  have M : Local.Match (Local.Actor.id n I) (t.place X0.hQ) (hu.place X0.hQ)
      (t.pick (Route.last j)) (fun u => some u) Q := by
    constructor
    · rintro i ⟨d,k⟩ u h
      obtain ⟨_, rfl⟩ := (hp i d k u).mp h
      exact le_rfl
    · intro i d u h
      obtain rfl := Option.some.inj h
      exact le_rfl
    · rintro i ⟨d,k⟩ u _ h
      obtain ⟨rfl, rfl⟩ := (hp i d k u).mp h
      exact ⟨d, trivial, rfl, fun _ _ => rfl⟩
    · intro i d u _ h
      obtain rfl := Option.some.inj h
      exact ⟨(d,j (i,d)), hj (i,d), (hp i d _ _).mpr ⟨rfl,rfl⟩, fun _ _ => rfl⟩
  have hm := M.compare (t.pick_fin _) copySome_id_fin ⟨X0.z,X0.cyc⟩ X0.fit
  rw [copySome_id] at hm
  rw [value, X0.value_safe hu]
  exact ((val_eq (p := p) _ _).mpr hm).symm

theorem first_value : t.value X0 (Route.first (I × D)) = X0.value t.first :=
  t.selected_value X0 (fun _ => 0) (fun _ => Nat.zero_le _) t.first_safe

theorem last_value : t.value X0 (Route.last t.len) = X0.value t.last :=
  t.selected_value X0 t.len (fun _ => le_rfl) t.last_safe

end Track

theorem Input.direct (X0 : Input n p I D Q) {u v : Site n I D}
    (hu : Safe Q u) (hv : Safe Q v) (B : Local.Actor n I)
    (hm : ∀ s, ∀ y : E n, ‖y‖ ≤ Q s →
      B.toPerm s.1 (u.c s + u.l s • y) = v.c s + v.l s • y) :
    X0.value u = X0.value v := by
  have M : Local.Match B (hu.place X0.hQ) (hv.place X0.hQ)
      (fun s => some s) (fun s => some s) Q := by
    constructor
    · intro i d s h
      obtain rfl := Option.some.inj h
      exact le_rfl
    · intro i d s h
      obtain rfl := Option.some.inj h
      exact le_rfl
    · intro i d s _ h
      obtain rfl := Option.some.inj h
      exact ⟨d, trivial, rfl, hm (i,d)⟩
    · intro i d s _ h
      obtain rfl := Option.some.inj h
      exact ⟨d, trivial, rfl, hm (i,d)⟩
  have he := M.compare copySome_id_fin copySome_id_fin ⟨X0.z,X0.cyc⟩ X0.fit
  simp only [copySome_id] at he
  rw [X0.value_safe hu, X0.value_safe hv]
  exact ((val_eq (p := p) _ _).mpr he).symm

end HTFirst.S
