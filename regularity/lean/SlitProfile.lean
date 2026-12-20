import ThinInternalPlaced

/-!
# Passive support constraints in a distinguished thin strip

The profile describes the other support conditions in the passive
variables. Only monotonicity, stability under contraction towards
zero, and eventual admission of the small central ball are required
here. Truncating the step also uses a realization by a cuttable region.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Set Metric Real ThinArray.Internal

variable {I P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

structure Profile (I P : Type) [NormedAddCommGroup P] [NormedSpace ℝ P] where
  allows : I → ℝ → ℝ → Set P
  grow : ∀ {i : I} {t s R S : ℝ}, s ≤ t → 0 ≤ R → R ≤ S → allows i t R ⊆ allows i s S
  radial : ∀ {i : I} {t R u : ℝ}, 0 ≤ u → u ≤ 1 → ∀ y ∈ allows i t R, u • y ∈ allows i t R
  central : ∀ (a : Weight I) (w : Witness a) (R : ℝ), 0 ≤ R →
    ∃ S : ℝ, 0 ≤ S ∧ ∀ᶠ i in cofinite, closedBall 0 (exp (-w.val i)*R) ⊆ allows i (w.val i) S

namespace Profile

variable {A : Profile I P} {a b : Weight I} {w : Witness a}
  {u v : I → ℝ} {x y : I → Diff (ℝ × P)}

def zone (A : Profile I P) (t R : ℝ) (i : I) :=
  box ℝ P t R ∩ Prod.snd ⁻¹' (A.allows i t R)

def Realized (A : Profile I P) : Prop :=
  ∀ a : Weight I, ∃ U : Region a (ℝ × P), U.Cuttable ∧
    ∀ (w : Witness a) (R : ℝ) (i : I), U.zone w R i = A.zone (w.val i) R i

def Held (A : Profile I P) (u : I → ℝ) (x : I → Diff (ℝ × P)) :=
  ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in cofinite, ∀ z : ℝ × P,
    z.2 ∉ A.allows i (u i) R → Rapid.act (x i) z = z

lemma Held.relax (h : A.Held u x) (e : ∀ᶠ i in cofinite, v i ≤ u i) : A.Held v x := by
  obtain ⟨R,hr,hR⟩ := h
  refine ⟨R,hr,?_⟩
  filter_upwards [e,hR] with i hi hj
  exact fun z hz => hj z (fun he => hz (A.grow hi hr le_rfl he))

lemma Held.congr (h : A.Held u x) (e : x =ᶠ[cofinite] y) : A.Held u y := by
  obtain ⟨R,hr,hR⟩ := h
  exact ⟨R,hr,(hR.and e).mono (fun _ hi => hi.2 ▸ hi.1)⟩

lemma Held.inv (h : A.Held u x) : A.Held u x⁻¹ := by
  obtain ⟨R,hr,hR⟩ := h
  exact ⟨R,hr,hR.mono fun i hi z hz => (x i).val.symm_apply_eq.mpr (hi z hz).symm⟩

lemma Held.mul (h : A.Held u x) (k : A.Held u y) : A.Held u (x*y) := by
  obtain ⟨R,hr,hR⟩ := h
  obtain ⟨S,hs,hS⟩ := k
  refine ⟨max R S,hr.trans (le_max_left ..),?_⟩
  filter_upwards [hR,hS] with i hi hj
  intro z hz
  rw [Pi.mul_apply,acts,Function.comp_apply,hj z (fun e => hz (A.grow le_rfl hs (le_max_right ..) e)),
    hi z (fun e => hz (A.grow le_rfl hr (le_max_left ..) e))]

lemma Held.support (h : A.Held w.val x) (k : Over w x) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ i in cofinite, Fixes (A.zone (w.val i) R i) (x i) := by
  obtain ⟨R,hr,hR⟩ := h
  obtain ⟨S,hs,hS⟩ := k.supports
  refine ⟨max R S,hr.trans (le_max_left ..),?_⟩
  filter_upwards [hR] with i hi
  intro z hz
  by_cases he : z ∈ box ℝ P (w.val i) S
  · exact hi z (fun e => hz ⟨box_le le_rfl hs (le_max_right ..) he,
      A.grow le_rfl hr (le_max_left ..) e⟩)
  exact hS i z he

lemma row_inv (x : fixed w ℝ P) : row x⁻¹ =ᶠ[cofinite] (row x)⁻¹ := by
  rw [← germ_eq,map_inv,row_eq,row_eq]
  rfl

lemma agent_mul (x y : tails a ℝ P) :
    (agent (x*y)).val =ᶠ[cofinite] (agent x).val * (agent y).val :=
  project_eq.mp (show project a (agent (x*y)) = project a (agent x * agent y) by
    rw [map_mul,agent_eq,agent_eq,agent_eq])

lemma agent_inv (x : tails a ℝ P) :
    (agent x⁻¹).val =ᶠ[cofinite] (agent x).val⁻¹ :=
  project_eq.mp (show project a (agent x⁻¹) = project a (agent x)⁻¹ by
    rw [map_inv,agent_eq,agent_eq])

def piece (A : Profile I P) (w : Witness a) : Subgroup (fixed w ℝ P) where
  carrier := {x | A.Held w.val (row x)}
  one_mem' := by
    have h : A.Held w.val (1:I → Diff (ℝ × P)) :=
      ⟨0,le_rfl,Eventually.of_forall (fun _ _ _ => rfl)⟩
    apply h.congr
    rw [← germ_eq,row_eq,map_one]
    rfl
  mul_mem' := fun {x y} hx hy => (Held.mul hx hy).congr (row_mul x y).symm
  inv_mem' := fun {x} hx => (Held.inv hx).congr (row_inv x).symm

def group (A : Profile I P) (a : Weight I) : Subgroup (tails a ℝ P) where
  carrier := {x | ∃ w : Witness a, A.Held w.val (agent x).val}
  one_mem' := by
    have h : A.Held a.initial.val (1:I → Diff (ℝ × P)) :=
      ⟨0,le_rfl,Eventually.of_forall (fun _ _ _ => rfl)⟩
    exact ⟨a.initial,h.congr (project_eq.mp (show project a 1 = project a (agent 1) by
      rw [map_one,agent_eq]))⟩
  mul_mem' := by
    rintro x y ⟨u,hu⟩ ⟨v,hv⟩
    exact ⟨u.meet v,((hu.relax (Eventually.of_forall (u.left v))).mul
      (hv.relax (Eventually.of_forall (u.right v)))).congr (agent_mul x y).symm⟩
  inv_mem' := by
    rintro x ⟨u,hu⟩
    exact ⟨u,hu.inv.congr (agent_inv x).symm⟩

end Profile
end HaefligerThurston.ThinArray.Slit
