import PlaceInsert

/-!
# Smooth packing of joint product diffeomorphisms

The output is itself represented by a family of compactly supported
product diffeomorphisms, with the assembly rate bounds on the full
derivatives. This proves smoothness across all accumulation points
in the joint variables.
-/

noncomputable section
namespace HaefligerThurston.Placement.Plan
open Rapid Metric Set
open ThinArray (Covers Joint)

variable {I S T D P : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {B : Plan I S} {K r : ℝ}

lemma arrange_window :
    MapsTo (arrange T D P) (closedBall 0 K ×ˢ window D P K r) (window D (T × P) K r) := by
  intro z hz
  have h := mem_closedBall_zero_iff.mp hz.2.2
  rw [Prod.norm_def] at h
  refine ⟨hz.2.1,mem_closedBall_zero_iff.mpr ?_⟩
  change ‖(z.2.2.1,z.1,z.2.2.2)‖ ≤ K
  rw [Prod.norm_def,Prod.norm_def]
  exact max_le (le_of_max_le_left h)
    (max_le (mem_closedBall_zero_iff.mp hz.1) (le_of_max_le_right h))

lemma slice_window {G : Diff (T × Space D P)} {p : T → Diff (Space D P)}
    (h : Covers G p) (he : Fixes (closedBall 0 K ×ˢ window D P K r) G) (t : T) :
    Fixes (window D P K r) (p t) := by
  intro x hx
  have e : G • (t,x) = (t,x) := he _ (fun k => hx k.2)
  rw [h] at e
  exact congrArg Prod.snd e

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] [FiniteDimensional ℝ T]

theorem gather_joint (hK : 1 ≤ K) {G : I → Diff (T × Space D P)}
    {p : I → T → Diff (Space D P)} (hg : Both B.A G) (hc : ∀ i, Covers (G i) (p i))
    (hf : ∀ i, Fixes (closedBall 0 K ×ˢ window D P K (B.radius i)) (G i)) :
    ∃ q : S → T → Diff (Space D P), Joint B.L q ∧
      ∀ t, B.Graph (fun i => p i t) (fun s => q s t) := by
  let e := arrange T D P
  let X : B.source D (T × P) K :=
    ⟨fun i => linearChange e (G i),vary_both _ B.nonneg hg (Moderate.const _ (norm_nonneg _))
      (Moderate.const _ (norm_nonneg _)),fun i => ThinArray.fixes_linear e (hf i) arrange_window⟩
  have h : Joint B.A p := ⟨G,hg,hc⟩
  let x (t : T) : B.source D P K :=
    ⟨fun i => p i t,h.slice (fun _ => t),fun i => slice_window (hc i) (hf i) t⟩
  let q := fun s t => B.gather hK (x t) s
  refine ⟨q,?_,fun t => gather_graph hK (x t)⟩
  have hX : Both B.L (B.gather hK X) := (B.collection hK X).1
  let Y := fun s => linearChange e.symm (B.gather hK X s)
  have hY : Both B.L Y := vary_both _ B.lower hX (Moderate.const _ (norm_nonneg _))
    (Moderate.const _ (norm_nonneg _))
  refine ⟨Y,hY,?_⟩
  intro s t z
  have he (i : I) (z : Space D P) :
      act (X.val i) (put t z) = put t (act ((x t).val i) z) := by
    change act (linearChange (arrange T D P) (G i)) (put t z) = _
    rw [put_linear,act,hc i]
    rfl
  have e₀ := (gather_graph hK (x t)).slice (gather_graph hK X) t he s z
  exact (put_inverse (B.gather hK X s) t z).trans
    ((congrArg (arrange T D P).symm e₀).trans ((arrange T D P).symm_apply_apply _))

end HaefligerThurston.Placement.Plan
