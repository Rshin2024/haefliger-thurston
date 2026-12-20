import Family.ADisjoint
import Family.CGroup
import Family.CTail

/-! Splitting a fixed prefix and a disappearing tail from a moving probe. -/
noncomputable section
namespace HTFamily
open Filter

variable {d : ℕ} [NeZero d]

theorem CHead.flat_sub_of_err {F f : Maps d} {p : D d} {r : Maps d} {ε : ℕ → ℝ}
    (h : CHead F f p r ε) (hsmall : err (forms r)) : flat (forms F - forms f) := by
  obtain ⟨_, hf, hp, hr, he, hpf, hrpf, _, _⟩ := h
  have hF : F = r * ((fun _ => p : Maps d) * f) := funext he
  rw [hF, hr.forms_disjoint (hp.mul hf) hrpf, hp.forms_disjoint hf hpf,
    ← add_assoc, add_sub_cancel_right]
  refine ⟨form p, ?_, ?_⟩
  · obtain ⟨_, _, hp⟩ := hp
    exact continuous_pi fun i =>
      (continuous_eval_const (fun j => basis (i j))).comp
        (hp 0).log_regular.continuous_iteratedFDeriv'
  · change err ((forms r + (fun _ => form p)) - (fun _ => form p))
    rwa [add_sub_cancel_right]

theorem CHead.flat_of_err {F : Maps d} {p : D d} {r : Maps d} {ε : ℕ → ℝ}
    (h : CHead F 1 p r ε) (hsmall : err (forms r)) : flat (forms F) := by
  simpa only [forms_id, sub_zero] using h.flat_sub_of_err hsmall

theorem CHead.flat_sub {F f : Maps d} {p : D d} {r : Maps d} {ε : ℕ → ℝ}
    (h : CHead F f p r ε) : flat (forms F - forms f) := by
  apply h.flat_sub_of_err
  obtain ⟨_, _, _, _, _, _, _, hs, he⟩ := h
  exact forms_small hs he

theorem CHead.flat {F : Maps d} {p : D d} {r : Maps d} {ε : ℕ → ℝ}
    (h : CHead F 1 p r ε) : HTFamily.flat (forms F) := by
  simpa only [forms_id, sub_zero] using h.flat_sub

end HTFamily
