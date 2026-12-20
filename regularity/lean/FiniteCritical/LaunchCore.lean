import FiniteCritical.LaunchDefs
import FiniteCritical.CalculusInitial
import FiniteCritical.Low

/-!
The initial fixed dilation, the uniform low-mode correction, and the final
averaging word compose with no change of the input scale.  In particular
the top norm bound is chosen before the requested integral gain.
-/
noncomputable section
namespace Critical.Launch
open Equiv MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {r m n : ℕ} {A B R S ε : ℝ}
  {F G : List (Perm E)} {Y H D : Perm E}

lemma reprice (h : Word.Rep (Small r R (A*ε)) F m Y)
    (hr : R ≤ S) (ha : A ≤ B) (he : 0 ≤ ε) :
    Word.Rep (Small r S (B*ε)) F m Y :=
  h.mono (fun _ s => s.mono hr (mul_le_mul_of_nonneg_right ha he))
    (fun _ t => t) le_rfl

lemma chain (p : Word.Rep (Small r R (A*ε)) F m (Y * H⁻¹))
    (q : Word.Rep (Small r S (B*ε)) G n (H * D⁻¹)) (hr : R ≤ S) (he : 0 ≤ ε) :
    Word.Rep (Small r S (max A B * ε)) (F ++ G) (m+n) (Y * D⁻¹) := by
  have p' := reprice p hr (le_max_left A B) he
  have q' := reprice q le_rfl (le_max_right A B) he
  have h := p'.mul_append q'
  rwa [mul_assoc,inv_mul_cancel_left] at h

lemma append_actors (h : ∀ x ∈ F, Actor R x) (k : ∀ x ∈ G, Actor S x) (e : R ≤ S) :
    ∀ x ∈ F ++ G, Actor S x := by
  intro x hx
  exact (List.mem_append.mp hx).elim (fun t => (h x t).mono e) (k x)

def Prepared (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (r : ℕ) (C₀ : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ (C c : ℝ) (F : List (Perm E)) (m : ℕ), 1 ≤ C ∧ 0 < c ∧
      (∀ x ∈ F, Actor 2 x) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ Y : Perm E, Small r 1 ε Y →
        ∃ H : Perm E, Small r (3/8) (C₀*ε) H ∧ Small (r-1) (3/8) (η*ε) H ∧
          Word.Rep (Small r 2 (C*ε)) F m (Y*H⁻¹)

/-- The interface of the integral descent, with the same scale ε on each side. -/
def Descent (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (μ : Measure E) (r : ℕ) (C₀ : ℝ) : Prop :=
  ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ δ : ℝ, 0 < δ →
    ∃ (η c C : ℝ) (F : List (Perm E)) (m : ℕ),
      0 < η ∧ 0 < c ∧ 1 ≤ C ∧ (∀ x ∈ F, Actor 4 x) ∧
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ c → ∀ H : Perm E,
        Small r (3/8) (C₀*ε) H → Small (r-1) (3/8) (η*ε) H →
        ∃ D : Perm E, Word.Rep (Small r 4 (C*ε)) F m (H*D⁻¹) ∧
          Small r (1/2) (C₁*ε) D ∧
          (∫ x, ‖iteratedFDeriv ℝ r ((D:E → E)-id) x‖^2 ∂μ) ≤ (δ*ε)^2

/-- Dilation to radius 1/4 followed by the fixed-first word of equation (6). -/
theorem prepare (I : Type) [Fintype I] [Nonempty I] (hr : 1 ≤ r) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ Prepared (EuclideanSpace ℝ I) r C₀ := by
  obtain ⟨g,B,hg,hB,compress⟩ := Calculus.initialAdmissible (EuclideanSpace ℝ I) r
  obtain ⟨C₀,h₀,remove⟩ := Low.removal I hr (zero_le_one.trans hB)
  refine ⟨C₀,h₀,?_⟩
  intro η hη
  obtain ⟨F,C,c,_,hc,_,hf,h⟩ := remove η hη
  refine ⟨max B C,min 1 c,[g] ++ F,1 + (Fintype.card I + 1),
    hB.trans (le_max_left _ _),lt_min zero_lt_one hc,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h'|h'
    · obtain rfl := List.mem_singleton.mp h'
      exact hg
    exact (hf x h').mono (by norm_num)
  intro ε he e Y hy
  obtain ⟨T,ht,pt⟩ := compress ε (le_min_iff.mp e).1 Y hy
  obtain ⟨W,H,tw,pw,s,t⟩ := h ε he (le_min_iff.mp e).2 T ht
  have eq : W = T * H⁻¹ := by rw [tw,mul_inv_cancel_right]
  rw [eq] at pw
  exact ⟨H,s,t,chain pt (reprice pw (by norm_num : (1:ℝ) ≤ 2) le_rfl he) le_rfl he⟩

/-- The constants are chosen in the order C₀, C₁, δ, η, and finally the
thresholds and two lists. This statement works for any measure. -/
theorem join [MeasurableSpace E] {μ : Measure E} {C₀ : ℝ}
    (p : Prepared E r C₀) (d : Descent E μ r C₀) : Ready E μ r := by
  obtain ⟨C₁,h₁,q⟩ := d
  refine ⟨C₁,h₁,?_⟩
  intro δ hδ
  obtain ⟨η,c,C,G,n,hη,hc,hC,hg,avg⟩ := q δ hδ
  obtain ⟨B,b,F,m,hB,hb,hf,h⟩ := p η hη
  refine ⟨4,max B C,min b c,F ++ G,m+n,by norm_num,hB.trans (le_max_left _ _),
    lt_min hb hc,append_actors hf hg (by norm_num),?_⟩
  intro ε he e Y hy
  obtain ⟨H,hH,hL,ph⟩ := h ε he.le (le_min_iff.mp e).1 Y hy
  obtain ⟨D,pd,hd,s⟩ := avg ε he.le (le_min_iff.mp e).2 H hH hL
  exact ⟨D,hd,s.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num)),
    chain ph pd (by norm_num) he.le⟩

theorem of_descent (I : Type) [Fintype I] [Nonempty I]
    {μ : Measure (EuclideanSpace ℝ I)} (hr : 1 ≤ r)
    (h : ∀ C₀ : ℝ, 1 ≤ C₀ → Descent (EuclideanSpace ℝ I) μ r C₀) :
    Ready (EuclideanSpace ℝ I) μ r := by
  obtain ⟨C₀,hC,p⟩ := prepare I hr
  exact join p (h C₀ hC)

end Critical.Launch
