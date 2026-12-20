import ThinInternalAction

/-!
# Internal transport for the discrete thin tail

The reference track compares first and final embeddings before
change of frame. A second comparison uses a spatial chart varying
along the actual track coordinate. The two calculations cancel the
translation and leave the prescribed endpoint transformation.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Internal
open Rapid Filter Set Tail Tail.Bar

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a b : Weight I}
  {T : Track a b D} {φ ψ : I → Spatial (D × P)} {p : ℕ}

structure Along (T : Track a b D) (φ ψ : I → Spatial (D × P)) : Prop where
  source : Motion b φ
  cost : Cost T.collar.val ψ
  adapt : Adapts T.collar ψ
  initial : ∀ᶠ i in cofinite, ∀ z ∈ T.strip P i, (ψ i).perm z = z
  terminal : ∀ᶠ i in cofinite, ∀ z ∈ T.strip P i,
    (ψ i).perm (T.offset P i z) = T.offset P i ((φ i).perm z)

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

lemma Along.beginning (h : Along T φ ψ) :
    (onStage h.cost h.adapt).comp T.start = T.toGap.drop := by
  apply MonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := project_surjective b D P x
  apply Subtype.ext
  change germAction ψ (T.start (project b x)).val = germ x.val
  rw [← row_eq,germAction_apply,germ_eq]
  filter_upwards [T.start_apply x,h.initial,T.fits x] with i hi he hx
  apply Subtype.ext
  unfold rechart
  rw [hi]
  have e := Region.agree_conj (x:=(1 : Equiv.Perm (D × P))) (y:=(ψ i).perm)
    (z:=(x.val i).val) he hx
  rw [one_mul,inv_one,mul_one] at e
  exact e.symm

omit [NormedSpace ℝ D] [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma Track.weight (T : Track a b D) : ∀ᶠ i in cofinite, a.val i ≤ b.val i :=
  T.collar.faster.eventually_le.mono (fun i hi => hi.trans (T.le i))

lemma Along.ending (h : Along T φ ψ) :
    (onStage h.cost h.adapt).comp T.stop =
      ((embed T.collar).comp T.stop).comp h.source.induce := by
  apply MonoidHom.ext
  intro x
  obtain ⟨x,rfl⟩ := project_surjective b D P x
  let y : arrays b D P := ⟨_,h.source.arrays x⟩
  apply Subtype.ext
  change germAction ψ (T.stop (project b x)).val = (T.stop (project b y)).val
  rw [← row_eq,← row_eq,germAction_apply,germ_eq]
  filter_upwards [T.stop_apply x,T.stop_apply y,h.terminal,T.fits x] with i hx hy he hf
  apply Subtype.ext
  change (ψ i).perm * (row (T.stop (project b x)) i).val * (ψ i).perm⁻¹ = _
  rw [hx,hy]
  change _ = T.offset P i * ((φ i).perm * (x.val i).val * (φ i).perm⁻¹) * (T.offset P i)⁻¹
  have e := Region.agree_conj (x:=T.offset P i * (φ i).perm)
    (y:=(ψ i).perm * T.offset P i) (z:=(x.val i).val) he hf
  rw [mul_inv_rev,mul_inv_rev] at e
  simp only [mul_assoc] at e ⊢
  exact e.symm

theorem Along.invariance (h : Along T φ ψ) (g : Motion a φ)
    (hp : 0 < p) (low : Vanishes (tails b D P) p) (z : ReducedH (tails b D P) p) :
    rmap g.induce p (rmap T.toGap.drop p z) = rmap T.toGap.drop p z := by
  have e := congrArg (rmap (onStage h.cost h.adapt) p) (T.endpoints_equal hp low z)
  rw [rmap_comp,rmap_comp,h.beginning,h.ending,← rmap_comp,← rmap_comp,
    T.embed_stop hp low] at e
  have hf : g.induce.comp T.toGap.drop =
      T.toGap.drop.comp h.source.induce := rfl
  rw [rmap_comp,hf,← rmap_comp]
  exact e.symm

def Transportable (a : Weight I) (φ : I → Spatial (D × P)) : Prop :=
  ∀ (b : Weight I) (V : Gap a b), ∃ (T : Track a b D) (ψ : I → Spatial (D × P)),
    T.toGap = V ∧ Along T φ ψ

theorem transport (g : Motion a φ) (h : Transportable a φ)
    (hp : 0 < p) (low : ∀ b : Weight I, Vanishes (tails b D P) p)
    (z : ReducedH (tails a D P) p) : rmap g.induce p z = z := by
  obtain ⟨b,V,x,rfl⟩ := stronger hp z
  obtain ⟨T,ψ,rfl,e⟩ := h b V
  exact e.invariance g hp (low b) x

theorem transport_two (g : Motion a φ) (h : Transportable a φ)
    (z : ReducedH (tails a D P) 2) : rmap g.induce 2 z = z :=
  transport g h (by decide) (fun b => vanishes_two b D P) z

end HaefligerThurston.ThinArray.Internal
