import SlitDirected

/-!
# Unions and intersections of bounded physical support shapes
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Set Filter Real Tail Tail.Bar Placement.Linear
open ThinArray.Internal.Comparison (Trivial)

variable {I E P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup P] [NormedSpace ℝ P] {a : Weight I} {p : ℕ}

namespace Profile

def union (A B : Profile I E) : Profile I E where
  allows i t R := A.allows i t R ∪ B.allows i t R
  grow := fun {_ _ _ _ _} e hr hs => union_subset_union (A.grow e hr hs) (B.grow e hr hs)
  radial := by
    intro i t R u hu hv x hx
    exact hx.imp (A.radial hu hv _) (B.radial hu hv _)
  central a w R hr := by
    obtain ⟨S,hs,hS⟩ := A.central a w R hr
    exact ⟨S,hs,hS.mono fun _ hi => hi.trans subset_union_left⟩

lemma Admissible.union {A B : Profile I E} (h : A.Admissible) (k : B.Admissible) :
    (A.union B).Admissible where
  slack a w R hr := by
    obtain ⟨S,hs,hS⟩ := h.slack a w R hr
    obtain ⟨T,ht,hT⟩ := k.slack a w R hr
    refine ⟨max S T,hs.trans (le_max_left ..),?_⟩
    filter_upwards [hS,hT] with i hi hj
    intro x hx y hy
    rcases hx with he|he
    · exact Or.inl (A.grow le_rfl hs (le_max_left ..) (hi x he y hy))
    exact Or.inr (B.grow le_rfl ht (le_max_right ..) (hj x he y hy))
  cutoff a w R hr := by
    obtain ⟨S,c,hs,hc,hS⟩ := h.cutoff a w R hr
    obtain ⟨T,d,ht,hd,hT⟩ := k.cutoff a w R hr
    refine ⟨max S T,_,hs.trans (le_max_left ..),(hc.add hd).add (hc.mul hd).neg,?_⟩
    filter_upwards [hS,hT] with i hi hj
    constructor
    · intro x hx
      simp only [Pi.add_apply,Pi.neg_apply,Pi.mul_apply]
      rcases hx with he|he
      · rw [hi.1 x he];ring
      rw [hj.1 x he];ring
    intro x hx
    have ha : x ∉ A.allows i (w.val i) S :=
      fun e => hx (Or.inl (A.grow le_rfl hs (le_max_left ..) e))
    have hb : x ∉ B.allows i (w.val i) T :=
      fun e => hx (Or.inr (B.grow le_rfl ht (le_max_right ..) e))
    simp only [Pi.add_apply,Pi.neg_apply,Pi.mul_apply,hi.2 _ ha,hj.2 _ hb,zero_mul,neg_zero,add_zero]

end Profile

namespace Shape

variable (U V : Shape I E)

def join : Shape I E := ⟨_,U.ok.union V.ok⟩

lemma join_region (a : Weight I) : (U.join V).solid a = (U.solid a).union (V.solid a) := by
  have eq : ((U.join V).solid a).zone = ((U.solid a).union (V.solid a)).zone := by
    funext w R i
    exact Set.inter_union_distrib_left _ _ _
  exact (show ∀ X Y : Region a E, X.zone = Y.zone → X = Y by
    rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h
    cases h
    rfl) _ _ eq

variable [FiniteDimensional ℝ E]

lemma mark_join (a : Weight I) : (U.join V).mark a = U.mark a ⊔ V.mark a := by
  rw [mark,join_region]
  exact (U.cuttable a).mark_union _

def Resolved (U : Shape I E) (a : Weight I) (p : ℕ) : Prop :=
  ∀ V : Shape I E, Resolution ((ball I E).mark a) ((U.meet V).mark a) p

variable {U V}

lemma Resolved.self (h : U.Resolved a p) :
    Resolution ((ball I E).mark a) (U.mark a) p := by
  have e := h U
  rwa [mark_meet,inf_idem] at e

theorem Resolved.join (h : U.Resolved a p) (k : V.Resolved a p) (hp : 0 < p) :
    (U.join V).Resolved a p := by
  intro W
  have e : (U.meet W).mark a ⊓ (V.meet W).mark a = (U.meet (W.meet (V.meet W))).mark a := by
    simp only [mark_meet,inf_assoc]
  have hm : Resolution ((ball I E).mark a) ((U.meet W).mark a ⊓ (V.meet W).mark a) p :=
    e.symm ▸ h _
  have he : ((U.join V).meet W).mark a = (U.meet W).mark a ⊔ (V.meet W).mark a := by
    rw [mark_meet,mark_join,mark_meet,mark_meet,inf_comm (U.mark a ⊔ V.mark a),
      inf_comm (U.mark a),inf_comm (V.mark a)]
    exact (W.cuttable a).distribute (V:=U.solid a) (W:=V.solid a) (U.cuttable a)
  rw [he]
  exact (h W).union (k W) hm hp ((U.meet W).cuttable a).cutoff

end Shape

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ P]

theorem Coordinates.resolved (B : Coordinates I E (ℝ × P)) (hp : 0 < p)
    (low : ∀ b : Weight I, Lower b (ℝ × P) Trivial p) (a : Weight I) :
    B.strip.Resolved a p :=
  fun U => ⟨(B.strip.meet U).ball_le a,B.intersection_lower U low a,B.ball_bijective U hp low a⟩

end HaefligerThurston.ThinArray.Slit
