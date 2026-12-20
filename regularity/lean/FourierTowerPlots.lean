import FourierTowerActors
/-!
# From actor counts and relative motion to joint smooth plots

The index set can contain any number of copies from each stage.
A single map from occurrences to rows and a clock gap suffice.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot AffinePlot.Sheets
open scoped Topology ContDiff
variable {ι J I : Type} [Fintype ι] {p : Bootstrap.Parameters}
  {f : Family J p} {V U : Row J → Set (Lifts ι)} {q : I → Row J} {m A : ℕ}
  {a : ThinArray.Weight I} {w : ThinArray.Witness a}

lemma relative (u v : Lifts ι) :
    action u-action v = displacement (u*v⁻¹) ∘ action v := by
  funext x
  simp only [Function.comp_apply,displacement,Pi.sub_apply,id_eq,action_mul,action_inv]

lemma composition {u v : Lifts ι} {c d : ℝ} (h : Rapid.Size (displacement u) m c)
    (g : Rapid.Size (displacement v) m d) :
    Rapid.Size (displacement u ∘ action v) m ((m.factorial:ℝ)*(d+1)^m*c) := by
  have hd := g.nonneg
  have hc := h.nonneg
  intro x i hi
  have e (j : ℕ) (hj : 1 ≤ j) (e : j ≤ i) :
      ‖iteratedFDeriv ℝ j (action v) x‖ ≤ (d+1)^j := by
    have hh := ThinArray.action_estimate (regular v).smooth (g x) j hj (e.trans hi)
    rwa [displacement,sub_add_cancel] at hh
  apply (norm_iteratedFDeriv_comp_le (n:=i) (regular u).smooth (action_smooth v)
    (by simp) x ((h _).mono hi le_rfl) e).trans
  rw [mul_right_comm (m.factorial:ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.factorial_le hi)) hc)
    (pow_le_pow_right₀ (le_add_of_nonneg_left hd) hi) (by positivity) (by positivity)

namespace Motion
variable (h : Motion f V)
include h

theorem difference (b : Motion f U) (hw : Assembly.Rates.Dominates (f.T ∘ q) w.val)
    {u v : I → Lifts ι} (hu : ∀ i, u i * (v i)⁻¹ ∈ V (q i))
    (hv : ∀ i, Actor U (q i).1 A (v i)) :
    ThinArray.Field w (fun i => action (u i)-action (v i)) := by
  have he := h.rapid hw (fun i => u i*(v i)⁻¹) hu
  refine ⟨fun i => (action_smooth _).sub (action_smooth _),fun r => ?_⟩
  obtain ⟨B,hB,hb⟩ := he.norm r
  obtain ⟨K,hK,hk⟩ := b.high_actor A r
  refine ⟨_,Rapid.rate_scale (by positivity : 0 ≤ (r.factorial:ℝ)*(K+1)^r) hB,fun i => ?_⟩
  rw [relative]
  exact composition (hb i) ((Tame.size _ _).mono le_rfl (hk _ _ (hv i)))

theorem normalized_plots (hw : Assembly.Rates.Dominates (f.T ∘ q) w.val)
    {u : I → Fin (m+1) → Lifts ι} {v : I → Lifts ι}
    (hu : ∀ i j, u i j * (v i)⁻¹ ∈ V (q i)) :
    ThinArray.Extension w (fun i (t : Point m) x =>
      mix (fun j => action (u i j) (action (v i)⁻¹ x)) t.val - x) :=
  ThinArray.periodic_relative (u:=u) (v:=v) fun j =>
    h.rapid hw _ (fun i => hu i j)

theorem varying_plots (b : Motion f U) (hw : Assembly.Rates.Dominates (f.T ∘ q) w.val)
    {u : I → Fin (m+1) → Lifts ι} {v : I → Lifts ι}
    (hu : ∀ i j, u i j * (v i)⁻¹ ∈ V (q i))
    (hv : ∀ i, Actor U (q i).1 A (v i)) :
    ThinArray.Extension w (fun i (t : Point m) x =>
      mix (fun j => action (u i j) x) t.val - action (v i) x) :=
  ThinArray.periodic_variation (u:=u) (v:=v) fun j =>
    h.difference b hw (fun i => hu i j) hv

theorem plots (b : Motion f U) (u : Row J → Fin (m+1) → Lifts ι) (v : Row J → Lifts ι)
    (hu : ∀ i j, u i j * (v i)⁻¹ ∈ V i) (hv : ∀ i, Actor U i.1 A (v i)) :
    ThinArray.Extension f.witness (fun i (t : Point m) x =>
      mix (fun j => action (u i j) (action (v i)⁻¹ x)) t.val - x) ∧
    ThinArray.Extension f.witness (fun i (t : Point m) x =>
      mix (fun j => action (u i j) x) t.val - action (v i) x) ∧
    ThinArray.CostField f.witness (fun i => displacement (v i)) :=
  ⟨h.normalized_plots (q:=id) f.witness_gap hu,
    h.varying_plots b (q:=id) f.witness_gap hu hv,
    b.actor_cost f.witness (ν:=Prod.fst) hv⟩

end Motion
end HaefligerThurston.Fourier.Tower
