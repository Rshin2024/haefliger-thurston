import PathsCollapse

/-! The hypotheses required to remove horizontal degrees.
Only the two active total degrees are involved. Additivity and the
differential identities need hold only on the prescribed subgroups. -/

noncomputable section
namespace HaefligerThurston.Paths.Collapse
open Refinement
open scoped Classical

variable {I M G : Type} [AddCommGroup M] [AddCommGroup G]
  {k n p : ℕ} (H : I → ℕ)
  (V : ∀ h, Assembly.Complex (Slice H h → M))
  (step : (I → M) → I → M)

structure Layout (H : I → ℕ) (V : ∀ h, Assembly.Complex (Slice H h → M))
    (p : ℕ) (step : (I → M) → I → M) : Prop where
  sub : ∀ x ∈ total H V (p+1), ∀ y ∈ total H V (p+1), step (x-y)=step x-step y
  down : ∀ x ∈ total H V (p+2), step x ∈ total H V (p+1)
  square : ∀ x ∈ total H V (p+2), step (step x)=0
  filtered : ∀ n, n=p+1 ∨ n=p+2 → ∀ k, k≤n → ∀ x ∈ total H V n, Below H k x →
    Below H k (step x) ∧ take H k (step x)=sign _ k ((V k).d (take H k x))

def Lower (H : I → ℕ) (V : ∀ h, Assembly.Complex (Slice H h → M)) (p : ℕ) : Prop :=
  ∀ k, 2≤k → k≤p+1 → Subsingleton ((V k).H (p+1-k))

def Edges (H : I → ℕ) (V : ∀ h, Assembly.Complex (Slice H h → M))
    (p : ℕ) (step : (I → M) → I → M) (φ : (V 0).H p →+ G) : Prop :=
  ∀ x : (V 1).cycles p, ∃ y : (V 0).cycles p,
    y.val=take H 0 (step (put H 1 x.val)) ∧ φ ((V 0).cls p y)=0

variable {H V step}

lemma lower_of_vanishing (h : ∀ k q, q<p → Subsingleton ((V k).H q)) : Lower H V p :=
  fun k a b => h k _ (by omega)

namespace Layout
variable (D : Layout H V p step)
include D

lemma closed {z : I → M} (hz : z ∈ total H V (p+1)) (hk : 0<k) (ht : k≤p+1)
    (h : Below H k z) (a : Below H 0 (step z)) :
    (V k).d (take H k z)=0 := by
  have e := (D.filtered (p+1) (.inl rfl) k ht z hz h).2
  rw [take_above H a hk] at e
  rw [←sign_twice k ((V k).d (take H k z)),←e,map_zero]

lemma reduce (low : Lower H V p) (m : ℕ) (hm : m≤p)
    {z : I → M} (hz : z ∈ total H V (p+1)) (h : Below H (m+1) z) (a : Below H 0 (step z)) :
    ∃ w ∈ total H V (p+1), Below H 1 w ∧ step w=step z := by
  induction m generalizing z with
  | zero => exact ⟨z,hz,h,rfl⟩
  | succ m ih =>
    have k : m+2≤p+1 := by omega
    have e := D.closed hz (k:=m+2) (by omega) k h a
    obtain ⟨v,hv,f⟩ := (V (m+2)).fill _ (low _ (by omega) k) (hz.2 _) e
    let u := put H (m+2) (sign _ (m+2) v)
    have hu : u ∈ total H V (p+2) := by
      apply put_mem H V (by omega)
      rw [show p+2-(m+2)=p+1-(m+2)+1 by omega]
      exact sign_mem _ hv
    have y := D.filtered (p+2) (.inr rfl) (m+2) (by omega) u hu (below_put H _ _)
    have t : take H (m+2) (step u)=take H (m+2) z := by
      rw [y.2]
      unfold u
      rw [take_put,sign_natural,sign_twice,f]
    have c : step (z-step u)=step z := by
      rw [D.sub _ hz _ (D.down _ hu),D.square _ hu,sub_zero]
    have g : Below H (m+1) (z-step u) := by
      apply drop H (below_sub H h y.1)
      rw [map_sub,t,sub_self]
    obtain ⟨w,hw,b,d⟩ := ih (by omega) (AddSubgroup.sub_mem _ hz (D.down _ hu)) g (by rw [c];exact a)
    exact ⟨w,hw,b,d.trans c⟩

end Layout
end HaefligerThurston.Paths.Collapse
