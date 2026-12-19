import FourierMixPrice
/-!
# Simultaneous choice of all mixed-word margins

The precision and the outer depth may affect the polynomial exponent
in H. The old-width power and the geometric time multiplier are fixed
earlier. Counting coefficients may be chosen after both low margins.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Filter Real

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {n k d h D p : ℕ} {z : Profile} {t : Bootstrap.Parameters}
  {α β θ W ε κ Λ : ℝ}

structure Design (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (t : Bootstrap.Parameters)
    (n d k h p : ℕ) (z : Profile) (D : ℕ) (α β θ W : ℝ) : Prop
    extends Margins ι t n d k h α β θ where
  fit : room ι n (z.level D) ≤ t.F
  clock : θ*horizon ι n z D ≤ 1/2
  walk : roomCost (degree ι n p z D) D t.ε W ≤ θ
  width : 0<W

lemma choose_margin (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n d k : ℕ) (z : Profile) (D : ℕ) (he : 0<ε) :
    ∃ θ : ℝ, 0<θ ∧ θ≤ε ∧ θ*limit ι n d k ≤ 1 ∧ θ*horizon ι n z D ≤ 1/2 := by
  let L := (horizon ι n z D:ℝ)
  have hl : 0≤L := Nat.cast_nonneg _
  obtain ⟨θ,h,e,a⟩ := choose_low ι n d k (min ε ((1/2)/(L+1))) (by positivity)
  have b := (le_div_iff₀ (show 0<L+1 by positivity)).mp (e.trans (min_le_right _ _))
  exact ⟨θ,h,e.trans (min_le_left _ _),a,by change θ*L≤1/2;linarith⟩

theorem feasible (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (n d k h p : ℕ) (z : Profile) (D : ℕ)
    (e : β<α) (he : 0<ε) (carry : α*κ+1 ≤ ((n+2:ℕ):ℝ))
    (hd : 0≤Λ) (hκ : 20*(1+Λ)<κ) :
    ∃ θ W : ℝ, 0<θ ∧ θ≤ε ∧ 0<W ∧
    ∀ (C A B : ℝ), 0≤C → 0≤A → 100*(1+C+((n+2:ℕ):ℝ)) ≤ B →
    ∃ t : Bootstrap.Parameters, Design ι t n d k h p z D α β θ W ∧
      t.κ=κ ∧ t.B=B ∧ t.C=C ∧ t.A=A ∧ t.d=Λ := by
  obtain ⟨θ,ht,hθ,hs,hc⟩ := choose_margin ι n d k z D he
  obtain ⟨W,η,hw,hη,hηθ,hm⟩ := roomCost_small (degree ι n p z D) D ht
  refine ⟨θ,W,ht,hθ,hw,?_⟩
  intro C A B hC hA hB
  let Q := ((n+2:ℕ):ℝ)
  let G := C+2+(2*(B+C+2*Q+20)+1)
  have h₀ : -θ < 0 := neg_neg_of_pos ht
  have all := (enough_order h₀ G 1).and ((enough_order e B h).and
    ((enough_order h₀ B h).and (enough_order (by norm_num : (1:ℝ)/10<1/3) G h)))
  obtain ⟨r,hr⟩ := eventually_atTop.mp all
  obtain ⟨t,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hε,hmin⟩ :=
    Bootstrap.feasible_parameters (Cut.offset ι 1) (r+1) hC (show 0≤Q by unfold Q;positivity)
      (room_ge (ι:=ι) n (z.level D)) hA hd hη hκ hB
  obtain ⟨a,b,c,l⟩ := hr (t.r₀-1) (by omega)
  have hg : t.gross=G := by rw [Bootstrap.Parameters.gross,h₃,h₉]
  have ma : Margins ι t n d k h α β θ := ⟨⟨h₄,h₈.ge,hε.trans hηθ,hs,by rwa [hg],
    by rwa [h₁]⟩,by rwa [h₂],by rwa [h₂],by rwa [hg],e⟩
  exact ⟨t,⟨ma,h₅.ge,hc,(roomCost_mono _ _ hε _).trans hm,hw⟩,h₁,h₂,h₃,h₆,h₇⟩

end HaefligerThurston.Fourier.Tower.Mix
