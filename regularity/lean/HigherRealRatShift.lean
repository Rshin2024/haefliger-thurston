import HigherRealRatNormal

/-! Dimension shifting with coefficients along a normal subgroup.
No appeal to a spectral sequence is required. -/

noncomputable section
namespace HaefligerThurston.RationalCE.Fixed
open Homogeneous Motion

variable {N G Q A B : Type} [Group N] [Group G] [Group Q] [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B] {n p q : ℕ}
  {E : Extension N G Q} {T : Motion G A} {R : Motion Q B} (W : Fixed E T R)
include W

lemma injective : Function.Injective W.back := Function.LeftInverse.injective W.retract

lemma base {F : Bi Q G A (p+1) 1} (h : Diagonal E T F) (hc : V F = 0)
    (hh : H F = 0) (hQ : R.Acyclic p) :
    ∃ Y : Bi Q G A p 0, Diagonal E T Y ∧ V (H Y) = F := by
  let f : C Q A (p+1) := fun u => F u (fun _ => 1)
  have he (u : Vec Q (p+1)) (v : Vec G 1) : F u v = f u :=
    closed_one 1 _ (congrFun hc u) _ _
  have hv (u) : W.back (W.front (f u)) = f u := by
    apply W.fixed
    intro i
    have e := congrFun (h.kernel u i) (fun _ => 1)
    rw [move_apply,he,he] at e
    exact e
  have hb : R.Exact (post W.front f) := by
    apply hQ
    · intro a;ext u
      have t := congrFun (h (E.s a) u) (fun _ => 1)
      rw [move_apply,E.ps,he,he] at t
      apply W.injective
      rw [move_apply,post_apply,post_apply,← E.ps a,← W.equiv,E.ps,hv,hv,t]
    · have hd : δ f = 0 := by
        ext u
        change δ (fun w => F w (fun _ => 1)) u = _
        rw [← H_apply,hh];rfl
      rw [δ_post,hd,map_zero]
  obtain ⟨b,hb,db⟩ := hb
  refine ⟨fun u _ => W.back (b u),?_,?_⟩
  · intro g u; ext v
    rw [move_apply,W.equiv,hb.eval]
  · ext u v
    rw [V_apply,δ_empty _ _ (nilVec G), H_apply, he]
    change δ (post W.back b) u = f u
    rw [δ_post,db,post_apply,post_apply,hv]

lemma shift {F : Bi Q G A (p+1) (q+1)} (h : Diagonal E T F)
    (hc : V F = 0) (hh : H F = 0) (hN : ∀ k, (T.along E.j).Acyclic (k+1))
    (hQ : R.Acyclic (p+q)) :
    ∃ Y : Bi Q G A p q, Diagonal E T Y ∧ V (H Y) = F := by
  induction q generalizing p with
  | zero => exact W.base h hc hh hQ
  | succ q ih =>
    obtain ⟨b,hb,db⟩ := h.solve_vertical hc (hN q)
    have hc' : V (H b) = 0 := by rw [VH,db,hh]
    rw [show p+(q+1) = p+1+q by omega] at hQ
    obtain ⟨y,hy,ey⟩ := ih hb.horizontal hc' (HH b) hQ
    obtain ⟨x,hx,ex⟩ := (hb.sub hy.vertical).solve_horizontal (by
      rw [map_sub,← VH,ey,sub_self])
    exact ⟨x,hx,by rw [ex,map_sub,VV,sub_zero,db]⟩

theorem acyclic (hN : ∀ k, (T.along E.j).Acyclic (k+1)) (hQ : R.Acyclic n) :
    T.Acyclic n := by
  intro f h hc
  let F : Bi Q G A (0+1) (n+1) := fun _ => f
  have hf : Diagonal E T F := fun g _ => h g
  have he : H F = 0 := by
    have hu : F = H (fun _ : Vec Q 0 => f) :=
      funext fun u => (δ_empty (fun _ => f) u (nilVec Q)).symm
    rw [hu,HH]
  obtain ⟨Y,hy,dy⟩ := W.shift hf (funext fun _ => hc) he hN (by simpa)
  refine ⟨Y (nilVec Q),?_,?_⟩
  · intro g
    have e := hy g (nilVec Q)
    rw [show L (E.p g) ∘ nilVec Q = nilVec Q from Subsingleton.elim _ _] at e
    exact e
  · have e := congrFun dy (fun _ => 1)
    rw [V_apply,H,δ_empty _ _ (nilVec Q)] at e
    exact e

end HaefligerThurston.RationalCE.Fixed
