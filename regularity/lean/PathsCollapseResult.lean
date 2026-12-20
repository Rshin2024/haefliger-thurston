import PathsCollapseLayout

/-!
# Reduction to edges and vanishing of the placed value

This treats a whole bounded family at once. In particular, the low
degree fillings are chosen on the actual simultaneous vertical
complexes with one simultaneous choice for each active slice.
-/

noncomputable section
namespace HaefligerThurston.Paths.Collapse
open Refinement
open scoped Classical

variable {I M G : Type} [AddCommGroup M] [AddCommGroup G]
  {k n p : ℕ} {H : I → ℕ}
  {V : ∀ h, Assembly.Complex (Slice H h → M)}
  {step : (I → M) → I → M}
namespace Layout
variable (D : Layout H V p step)
include D

theorem two_rows (low : Lower H V p) {z : I → M}
    (hz : z ∈ total H V (p+1)) (a : Below H 0 (step z)) :
    ∃ v ∈ (V 0).chain (p+1), ∃ x : (V 1).cycles p,
      take H 0 (step z) = (V 0).d v + take H 0 (step (put H 1 x.val)) := by
  obtain ⟨w,hw,b,d⟩ := D.reduce low p le_rfl hz hz.1 a
  have c : take H 1 w ∈ (V 1).chain p := hw.2 1
  have e := D.closed hw zero_lt_one (Nat.le_add_left 1 p) b (by rw [d];exact a)
  let x : (V 1).cycles p := ⟨_,c,e⟩
  let u := put H 1 x.val
  have hu : u ∈ total H V (p+1) := slice_mem H V hw 1
  have g : Below H 0 (w-u) := by
    apply drop H (below_sub H b (below_put H _ _))
    rw [map_sub]
    rw [take_put];exact sub_self _
  have h := AddSubgroup.sub_mem _ hw hu
  have q := (D.filtered _ (.inl rfl) 0 (Nat.zero_le _) _ h g).2
  rw [D.sub _ hw _ hu,map_sub,d,Refinement.sign_zero] at q
  exact ⟨_,h.2 0,x,sub_eq_iff_eq_add.mp q⟩

theorem kill (low : Lower H V p) (φ : (V 0).H p →+ G)
    (edge : Edges H V p step φ) (y : (V 0).cycles p)
    {z : I → M} (hz : z ∈ total H V (p+1))
    (a : step z = put H 0 y.val) :
    φ ((V 0).cls p y)=0 := by
  obtain ⟨v,hv,x,hx⟩ := D.two_rows low hz (by rw [a];exact below_put H 0 _)
  obtain ⟨u,e,d⟩ := edge x
  rw [a,take_put,←e] at hx
  have h : (V 0).cls p y=(V 0).cls p u :=
    ((V 0).cls_eq p y u).mpr ⟨v,hv,(eq_sub_iff_add_eq.mpr hx.symm)⟩
  rw [h,d]

theorem vanish (van : ∀ k q, q<p → Subsingleton ((V k).H q))
    (φ : (V 0).H p →+ G) (edge : Edges H V p step φ) (y : (V 0).cycles p)
    {z : I → M} (hz : z ∈ total H V (p+1)) (a : step z = put H 0 y.val) :
    φ ((V 0).cls p y)=0 :=
  D.kill (lower_of_vanishing van) φ edge y hz a

end Layout
end HaefligerThurston.Paths.Collapse
