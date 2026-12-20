import HigherRealSymmetric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Both determinant exclusions on concrete symmetric arrays

Freeze the fewer-than-d active columns of the sign of the putative
character. A signed orthogonal projection annihilating those arguments
acts on all the other arguments by an idempotent. The evaluation along
its exponential has a finite limit at minus infinity, incompatible with
a negative infinitesimal weight unless the initial evaluation vanishes.
-/

noncomputable section
namespace HaefligerThurston.HigherReal
open Matrix Module Filter
open scoped Topology

variable {A D L J : Type} [Fintype D]

omit [Fintype D] in
lemma ode_zero {g : ℝ → ℝ} {c b : ℝ} (hc : c < 0)
    (hd : ∀ t, HasDerivAt g (c * g t) t) (ht : Tendsto g atBot (𝓝 b)) : g 0 = 0 := by
  let h := fun t => Real.exp (-c*t) * g t
  have hh (t) : HasDerivAt h 0 t := by
    refine ((((hasDerivAt_id' t).const_mul (-c)).exp).mul (hd t)).congr_deriv ?_
    ring
  have const := is_const_of_deriv_eq_zero (f:=h) (fun t => (hh t).differentiableAt)
    (fun t => (hh t).deriv)
  have lim : Tendsto h atBot (𝓝 (0 * b)) :=
    (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot (neg_pos.mpr hc))).mul ht
  have lim' : Tendsto h atBot (𝓝 (h 0)) :=
    tendsto_const_nhds.congr (fun t => const 0 t)
  simpa [h] using tendsto_nhds_unique lim' lim

/-- A real orthogonal rank-one projection annihilating a short list. -/
lemma orthogonal_rank_one (s : Finset L) (hs : s.card < Fintype.card D)
    (y : L → D → ℝ) :
    ∃ P : Matrix D D ℝ, Pᵀ = P ∧ P.trace = 1 ∧ (∀ v, P *ᵥ P *ᵥ v = P *ᵥ v) ∧
      ∀ l ∈ s, P *ᵥ y l = 0 := by
  let M : Matrix (↥s) D ℝ := of fun l => y l.val
  have hk : LinearMap.ker M.mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa [finrank_pi] using hs)
  obtain ⟨u,hu,hne⟩ := (LinearMap.ker _).ne_bot_iff.mp hk
  have eq : M *ᵥ u = 0 := LinearMap.mem_ker.mp hu
  have hn : u ⬝ᵥ u ≠ 0 := fun h => hne (dot_self_zero h)
  let P := (u ⬝ᵥ u)⁻¹ • vecMulVec u u
  have pm (w : D → ℝ) : P *ᵥ w = ((u ⬝ᵥ u)⁻¹ * (u ⬝ᵥ w)) • u := by
    funext i
    simp only [P,smul_mulVec,vecMulVec_mulVec,Pi.smul_apply,smul_eq_mul]
    change (u ⬝ᵥ u)⁻¹ * (u i * (u ⬝ᵥ w)) = _
    ring
  refine ⟨P,by simp [P],by simp [P,trace_vecMulVec,hn],?_,?_⟩
  · intro v
    have pu : P *ᵥ u = u := by rw [pm,inv_mul_cancel₀ hn,one_smul]
    rw [pm v,mulVec_smul,pu]
  · intro l hl
    have hz : y l ⬝ᵥ u = 0 := congrFun eq ⟨l,hl⟩
    rw [pm,dotProduct_comm u (y l),hz,mul_zero,zero_smul]

/-- A curve through a column y with initial velocity Qy. -/
def curve (Q : L → Matrix D D ℝ) (y : L → D → ℝ) (t : ℝ) (l : L) :=
  y l + (Real.exp t - 1) • (Q l *ᵥ y l)

lemma curve_zero (Q : L → Matrix D D ℝ) (y : L → D → ℝ) : curve Q y 0 = y := by
  funext l
  simp [curve]

lemma curve_deriv (Q : L → Matrix D D ℝ) (y : L → D → ℝ)
    (hq : ∀ l, Q l *ᵥ Q l *ᵥ y l = Q l *ᵥ y l)
    (t : ℝ) (l : L) (k : D) :
    HasDerivAt (fun u => curve Q y u l k) ((Q l *ᵥ curve Q y t l) k) t := by
  unfold curve
  simp only [mulVec_add,mulVec_smul,hq,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  refine ((((Real.hasDerivAt_exp t).sub_const 1).mul_const _).const_add _).congr_deriv ?_
  ring

lemma curve_limit (Q : L → Matrix D D ℝ) (y : L → D → ℝ) :
    Tendsto (curve Q y) atBot (𝓝 (fun l => y l + (0 - 1 : ℝ) • (Q l *ᵥ y l))) := by
  apply tendsto_pi_nhds.mpr
  intro l
  exact tendsto_const_nhds.add ((Real.tendsto_exp_atBot.sub_const _).smul_const _)

namespace Profile
variable [DecidableEq J] [Fintype L] (p : Profile A L J)

/-- Number of active columns is counted independently of their degrees. -/
def columns (s : Finset (Option J)) (std : Bool) : Finset L :=
  Finset.univ.filter fun l => p.owner l ∈ s ∧ p.std l = std

variable [DecidableEq D]

omit [DecidableEq D] in
lemma signed_projector (s : Finset (Option J)) (std : Bool)
    (hs : (p.columns s std).card < Fintype.card D)
    (y : L → D → ℝ) :
    ∃ X : Matrix D D ℝ, X.trace = (if std then -1 else 1) ∧
      ∀ l, (p.localFrame s X l)ᵀ *ᵥ (p.localFrame s X l)ᵀ *ᵥ y l =
        (p.localFrame s X l)ᵀ *ᵥ y l := by
  obtain ⟨P,ht,htr,hp,hk⟩ := orthogonal_rank_one _ hs y
  refine ⟨if std then -P else P,by cases std <;> simp [htr],?_⟩
  intro l
  by_cases h : p.owner l ∈ s
  · by_cases he : p.std l = std
    · have e := hk l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h,he⟩)
      cases std <;> simp [localFrame,frame,h,he,ht,e,Matrix.neg_mulVec]
    · cases std <;> cases hl : p.std l <;>
        simp_all only [not_true_eq_false,Bool.false_eq_true,Bool.true_eq_false]
      all_goals simp [localFrame,frame,h,hl,ht,hp]
  · simp [localFrame,h]

variable [DecidableEq A] [Fintype A]

/-- A dimension bound for a selected sign rules out that trace character
on the symmetric arrays. The proof also works when one kind has zero
active columns. -/
lemma no_weight (s : Finset (Option J)) (std : Bool)
    (hs : (p.columns s std).card < Fintype.card D)
    (v : (A → D) → ℝ) (hv : v ∈ p.symmetric D)
    (c : ℝ) (hc : c * (if std then -1 else 1) < 0)
    (he : ∀ X : Matrix D D ℝ, p.raw s X *ᵥ v = (c * X.trace) • v) : v = 0 := by
  apply p.separate hv
  intro y
  obtain ⟨X,htr,hq⟩ := p.signed_projector s std hs y
  let Q := fun l => (p.localFrame s X l)ᵀ
  have lim := (p.probe_continuous v).continuousAt.tendsto.comp (curve_limit Q y)
  have hd (t : ℝ) := p.pairing_deriv s X (curve Q y) t (curve_deriv Q y hq t) v
  simp only [he,htr,dotProduct_smul,smul_eq_mul] at hd
  simpa only [curve_zero] using ode_zero hc hd lim



/-- The two dimension inequalities needed for the actual column profile. -/
structure Narrow (D : Type) [Fintype D] : Prop where
  standard : (Finset.univ.filter fun l => p.std l = true).card < Fintype.card D
  movingDual : (Finset.univ.filter fun l => p.std l = false ∧ p.owner l ≠ none).card <
    Fintype.card D

omit [DecidableEq A] [Fintype A] [DecidableEq D] in
lemma standard_count (h : p.Narrow D) (s : Finset (Option J)) :
    (p.columns s true).card < Fintype.card D :=
  (Finset.card_le_card fun _ hl => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp hl).2.2⟩).trans_lt h.standard

omit [DecidableEq A] [Fintype A] [DecidableEq D] in
lemma dual_count (h : p.Narrow D) (s : Finset (Option J)) (hn : none ∉ s) :
    (p.columns s false).card < Fintype.card D :=
  (Finset.card_le_card fun _ hl => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp hl).2.2,fun e =>
      hn (e ▸ (Finset.mem_filter.mp hl).2.1)⟩).trans_lt h.movingDual

omit [Fintype L] in
lemma center (s : Finset (Option J)) :
    ∃ c : ℝ, p.raw s (1 : Matrix D D ℝ) = c • 1 := by
  let w (l : L) : ℝ := if p.owner l ∈ s then (if p.std l then 1 else -1) else 0
  have he (l : L) : p.localFrame s (1 : Matrix D D ℝ) l = w l • 1 := by
    by_cases h : p.owner l ∈ s
    · cases e : p.std l <;> simp [localFrame,frame,w,h,e]
    · simp [localFrame,w,h]
  refine ⟨∑ a, w (p.col a),?_⟩
  simp only [raw,LinearMap.comp_apply,tensor,LinearMap.coe_mk,AddHom.coe_mk,
    he,map_smul,pos_one,Finset.sum_smul]

lemma anchored (h : p.Narrow D) (s : Finset (Option J)) (hn : none ∈ s)
    (r : ℝ) (hr : 0 ≤ r) (v : (A → D) → ℝ) (hv : v ∈ p.symmetric D)
    (e : ∀ X : Matrix D D ℝ, p.act s X *ᵥ v = (r*X.trace) • v) : v = 0 := by
  apply p.no_weight s true (p.standard_count h s) v hv (r+1) (by simp;linarith)
  intro X
  have he := e X
  rw [act_apply,ite_eq_left hn,sub_mulVec,smul_mulVec,one_mulVec,sub_eq_iff_eq_add] at he
  rw [he,←add_smul,add_mul,one_mul]

lemma moving (h : p.Narrow D) (s : Finset (Option J)) (hn : none ∉ s)
    (v : (A → D) → ℝ) (hv : v ∈ p.symmetric D)
    (e : ∀ X : Matrix D D ℝ, X.trace = 0 → p.act s X *ᵥ v = 0) :
    ∀ X, p.act s X *ᵥ v = 0 := by
  obtain ⟨c,hc⟩ := p.center (D:=D) s
  have he (X : Matrix D D ℝ) : p.act s X = p.raw s X := by simp [act_apply,hn]
  have hd : (Fintype.card D : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.zero_le _ |>.trans_lt h.standard).ne'
  have ht (X : Matrix D D ℝ) :
      p.raw s X *ᵥ v = (c/Fintype.card D * X.trace) • v := by
    have h0 : (X - (X.trace / (Fintype.card D : ℝ)) • 1).trace = 0 := by
      rw [trace_sub,trace_smul,trace_one,smul_eq_mul,div_mul_cancel₀ _ hd,sub_self]
    have he0 := e _ h0
    rw [he,map_sub,map_smul,hc,sub_mulVec,sub_eq_zero,smul_mulVec,smul_mulVec,
      one_mulVec,smul_smul,div_mul_eq_mul_div,mul_comm X.trace c,←div_mul_eq_mul_div] at he0
    exact he0
  intro X
  rw [he,ht]
  rcases lt_trichotomy (c/Fintype.card D) 0 with neg|eq|pos
  · rw [p.no_weight s false (p.dual_count h s hn) v hv _ (by simpa using neg) ht,smul_zero]
  · rw [eq,zero_mul,zero_smul]
  · rw [p.no_weight s true (p.standard_count h s) v hv _ (by simpa using pos) ht,smul_zero]

end Profile
end HaefligerThurston.HigherReal
