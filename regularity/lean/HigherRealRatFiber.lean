import HigherRealRatLine

/-! Polynomial primitives along a single nonzero vector in a rational
vector space. The primitive can be selected linearly. -/

noncomputable section
namespace HaefligerThurston.RationalCE

variable {D : (ℚ → ℚ) →ₗ[ℚ] ℚ} {V : Type} [AddCommGroup V] [Module ℚ V]

lemma shiftSolve.product (h : shiftSolve D) {f : V × ℚ → ℚ} (hf : Poly f) :
    ∃ u : V × ℚ → ℚ, Poly u ∧ ∀ y z, D (fun t => u (y,t+z)) = f (y,z) := by
  have hs := hf.sep
  clear hf
  induction hs with
  | @prod f g a b =>
    obtain ⟨v,hv,ev⟩ := h _ b
    refine ⟨_,(a.comp (IsMap.lin (LinearMap.fst ℚ V ℚ))).mul
      (hv.comp (IsMap.lin (LinearMap.snd ℚ V ℚ))),fun y z => ?_⟩
    exact (map_smul D (f y) (fun t => v (t+z))).trans (by rw [ev];rfl)
  | add _ _ i j =>
    obtain ⟨u,hu,eu⟩ := i
    obtain ⟨v,hv,ev⟩ := j
    exact ⟨_,hu.add hv, fun y z =>
      (map_add D (fun t => u (y,t+z)) (fun t => v (y,t+z))).trans
        (by rw [eu,ev])⟩

lemma shiftSolve.fiber (h : shiftSolve D) {x : V} (hx : x ≠ 0) (f : P V) :
    ∃ u : P V, ∀ z, D (fun t => u.val (z+t • x)) = f.val z := by
  obtain ⟨l,hl⟩ := Module.Projective.exists_dual_eq_one ℚ hx
  have hp : Poly (fun w : V × ℚ => f.val (w.1 + w.2 • x)) :=
    (regular f).comp ((IsMap.lin (LinearMap.fst ℚ V ℚ)).add
      ((IsMap.const x).smul (Poly.lin (LinearMap.snd ℚ V ℚ))))
  obtain ⟨u,hu,eu⟩ := h.product hp
  let r := fun z : V => z - l z • x
  have hr : IsMap r := IsMap.id.sub ((IsMap.const x).smul (Poly.lin l))
  refine ⟨⟨_,hu.comp (hr.pair (IsMap.lin l))⟩,fun z => ?_⟩
  have he (t : ℚ) : (r (z + t • x), l (z + t • x)) = (r z,t+l z) := by
    simp only [r,map_add,map_smul,hl,smul_eq_mul,mul_one,add_smul]
    exact Prod.ext (by abel_nf) (add_comm _ _)
  change D (fun t => u (r (z+t • x),l (z+t • x))) = _
  simp only [he,eu,r,sub_add_cancel]

lemma shiftSolve.kernel {x : V} {f : P V} (h : ∀ z, D (fun t => f.val (z+t • x)) = 0)
    (tr : ∀ g : ℚ → ℚ, Poly g → (∀ a, D (fun t => g (t+a)) = 0) → ∀ b, g b = g 0)
    (z : V) (c : ℚ) : f.val (z+c • x) = f.val z := by
  have hp := (regular f).comp ((IsMap.const z).add (line_poly x))
  have he : ∀ a : ℚ, D (fun t => f.val (z+(t+a) • x)) = 0 := by
    intro a
    simp only [add_comm _ a,add_smul,← add_assoc,h]
  simpa using tr _ hp he c

variable {L : Type} [LieRing L] [LieAlgebra ℚ L] [FiniteDimensional ℚ L]
open Hopf

theorem central_surjective (ts : Terms) {x : L} (hx : x ≠ 0)
    (hc : ∀ y : L, ⁅y,x⁆ = 0) : Function.Surjective (ρ ts x) := by
  intro f
  obtain ⟨u,hu⟩ := derivative_solve.fiber hx f
  refine ⟨u, P_ext fun z => ?_⟩
  have he (t : ℚ) := law_add (show ⁅z,t • x⁆ = 0 by rw [lie_smul,hc,smul_zero]) ts
  simp only [ρ_apply,he,hu]

theorem central_kernel {ts : Terms} {x : L} (hc : ∀ y : L, ⁅y,x⁆ = 0)
    (f : P L) (hf : ρ ts x f = 0) (z : L) (c : ℚ) : f.val (z+c • x) = f.val z := by
  apply shiftSolve.kernel (D := coeff 1) _ (fun _ => derivative_constant) z c
  intro y
  have he (t : ℚ) := law_add (show ⁅y,t • x⁆ = 0 by rw [lie_smul,hc,smul_zero]) ts
  have h := congrArg (fun v : P L => v.val y) hf
  change (ρ ts x f).val y = 0 at h
  simpa only [ρ_apply,he] using h

theorem translation_surjective {x : V} (hx : x ≠ 0) (f : P V) :
    ∃ u : P V, ∀ z, u.val (z+x) - u.val z = f.val z := by
  obtain ⟨u,hu⟩ := difference_solve.fiber hx f
  exact ⟨u,fun z => by simpa only [difference_apply,one_smul,zero_smul,add_zero] using hu z⟩

theorem translation_kernel {x : V} (f : P V) (hf : ∀ z, f.val (z+x) = f.val z)
    (z : V) (c : ℚ) : f.val (z+c • x) = f.val z := by
  apply shiftSolve.kernel (D := difference) _ _ z c
  · intro y; simp [difference_apply,hf]
  · intro g hg he
    apply difference_constant hg (one_ne_zero : (1:ℚ) ≠ 0)
    intro a
    simpa only [difference_apply,zero_add,sub_eq_zero] using he a

end HaefligerThurston.RationalCE
