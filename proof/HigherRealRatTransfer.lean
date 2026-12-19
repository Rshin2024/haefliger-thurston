import HigherRealRatEdge

/-!
# Transfer by a finite zigzag of the two coboundaries

Starting at any positive exterior degree, solve horizontally on the
target and apply the vertical differential. At horizontal degree zero
use the CE hypothesis. On the return pass solve vertically on the source.
-/

noncomputable section
namespace HaefligerThurston.RationalCE.Double
open Homogeneous WeightedCE Hopf

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  [FiniteDimensional ℚ L] [FiniteDimensional ℚ M] {ts : Terms}
  {ha : AssociativeOn ts L} {hb : AssociativeOn ts M}
  {u : L →ₗ⁅ℚ⁆ M} {p q : ℕ}

lemma base (ha : AssociativeOn ts L) (kill : WeightedCE.Kills u (q+1))
    {F : Cell hb 1} (he : (coeffs hb).Equivariant F) (hr : Row (q+1) F)
    (hc : δ F = 0) (hd : vert F = 0) :
    ∃ B : Cell ha 0, (coeffs ha).Equivariant B ∧ Row q B ∧
      δ (vert B) = transport ha u F := by
  let v : Vec (GroupOf hb) 1 := fun _ => 1
  have ht : Const (F v) := by
    apply const_of_invariant (ha := hb)
    intro g
    have e := he.eval g v
    rwa [closed_one 1 F hc _ v] at e
  obtain ⟨b,hb',hb'',db⟩ := ce_edge kill (hr v) ht (congrFun hd v)
  refine ⟨fun _ => b,fun g => funext fun _ => hb''.invariant g,fun _ => hb',?_⟩
  funext w
  rw [δ_empty _ _ (nilVec _),vert_apply,transport_apply,closed_one 1 F hc _ v]
  exact db

def Transferred (ha : AssociativeOn ts L) (hb : AssociativeOn ts M)
    (u : L →ₗ⁅ℚ⁆ M) (p q : ℕ) :=
  ∀ F : Cell hb (p+1), (coeffs hb).Equivariant F → Row (q+1) F →
    δ F = 0 → vert F = 0 →
    ∃ B : Cell ha p, (coeffs ha).Equivariant B ∧ Row q B ∧
      δ (vert B) = transport ha u F

lemma δ_sub {X A : Type} [AddCommGroup A] (f b : C X A p) :
    δ (f-b) = δ f - δ b := map_sub _ _ _

lemma vert_sub (f b : Cell ha p) :
    vert (f-b) = vert f - vert b :=
  funext fun v => D_sub _ (f v) (b v)

lemma lift_step [LieRing.IsNilpotent M] (ht : Normalized ts)
    (h : Transferred ha hb u p q)
    {F : Cell hb (p+2)} (he : (coeffs hb).Equivariant F) (hr : Row q F)
    (hc : δ F = 0) (hd : vert F = 0) :
    ∃ X : Cell ha (p+1), (coeffs ha).Equivariant X ∧ Row q X ∧
      δ X = transport ha u F ∧ vert X = 0 := by
  obtain ⟨b,hb',hrb,db⟩ := horizontal he hr hc
  have hcb : δ (vert b) = 0 := by rw [commute,db,hd]
  obtain ⟨c,hec,hrc,ec⟩ := h _ (vert_equiv hb') hrb.differential hcb (square ht b)
  let X := transport ha u b - δ c
  refine ⟨X,(equiv_transport ha u hb').sub hec.closed,
    (hrb.transport ha u).sub hrc.δ,?_,?_⟩
  · unfold X
    rw [δ_sub,Homogeneous.square,δ_transport,db]
    funext v
    apply LinearMap.ext
    intro z
    rw [Pi.sub_apply,Pi.zero_apply,LinearMap.sub_apply,LinearMap.zero_apply,sub_zero]
  · unfold X
    rw [vert_sub,vert_transport,← commute,ec]
    funext v
    apply LinearMap.ext
    intro z
    rw [Pi.sub_apply,LinearMap.sub_apply,sub_self];rfl

theorem transfer [LieRing.IsNilpotent L] [LieRing.IsNilpotent M]
    (ha : AssociativeOn ts L) (hb : AssociativeOn ts M) (ht : Normalized ts)
    (kill : WeightedCE.Kills u (p+(q+1))) :
    Transferred ha hb u p q := by
  induction p generalizing q with
  | zero =>
    rw [zero_add] at kill
    exact fun _ => base ha kill
  | succ p ih =>
    intro F he hr hc hd
    rw [show p+1+(q+1) = p+(q+1+1) by omega] at kill
    obtain ⟨X,hx,hxr,dx,hv⟩ := lift_step ht (ih kill) he hr hc hd
    obtain ⟨b,heb,hrb,db⟩ := vertical ht hx hxr hv
    exact ⟨b,heb,hrb,by rw [db,dx]⟩

theorem bottom [LieRing.IsNilpotent L] [LieRing.IsNilpotent M]
    (ha : AssociativeOn ts L) (ht : Normalized ts) (kill : WeightedCE.Kills u (p+1))
    {F : Cell hb (p+2)} (he : (coeffs hb).Equivariant F) (hr : Row 0 F)
    (hc : δ F = 0) (hd : vert F = 0) :
    ∃ X : Cell ha (p+1), (coeffs ha).Equivariant X ∧ Row 0 X ∧
      δ X = transport ha u F ∧ vert X = 0 :=
  lift_step ht (transfer (q:=0) ha hb ht kill) he hr hc hd

end HaefligerThurston.RationalCE.Double
