import FourierTowerLocal
/-!
# Simultaneous finite-order margins before beginning the iteration

The old-actor and incoming-diameter tests may prescribe arbitrarily
many *fixed* spatial orders. Their precision requirements are chosen
before the bootstrap order. Increasing the initial time then pays only
a finite collection of constants.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real
open scoped Topology ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {p : Bootstrap.Parameters}
    {d k N h : ℕ} {α β θ κ C B M A D ε : ℝ}

structure Margins (ι : Type) [Fintype ι] [DecidableEq ι] (p : Bootstrap.Parameters)
    (N d k h : ℕ) (α β θ : ℝ) : Prop extends Gate ι p N d k θ α where
  incoming : Need α β p.B h (p.r₀-1)
  old : Need 0 (-θ) p.B h (p.r₀-1)
  motion : Need (1/3) (1/10) p.gross h (p.r₀-1)
  margin : β<α

structure Early (p : Bootstrap.Parameters) (α β θ T : ℝ) : Prop where
  old : Paid 0 (-θ) T (p.r₀-1)
  fine : Paid α β T (p.r₀-1)
  motion : Paid (1/3) (1/10) T (p.r₀-1)

lemma early (p : Bootstrap.Parameters) (e : β<α) (ht : 0<θ) :
    ∀ᶠ T in atTop, Early p α β θ T := by
  filter_upwards [enough_time (by linarith : -θ<0) (p.r₀-1),enough_time e (p.r₀-1),
    enough_time (by norm_num : (1:ℝ)/10<1/3) (p.r₀-1)] with T a b c using ⟨a,b,c⟩

lemma choose_precision (α κ : ℝ) : ∃ N : ℕ, α*κ+1 ≤ ((N+2:ℕ):ℝ) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (α*κ+1)
  exact ⟨n,hn.le.trans (Nat.cast_le.mpr (Nat.le_add_right _ _))⟩

lemma choose_low (ι : Type) [Fintype ι] [DecidableEq ι] (N d k : ℕ) (ε : ℝ) (he : 0<ε) :
    ∃ θ : ℝ, 0<θ ∧ θ≤ε ∧ θ*limit ι N d k ≤ 1 := by
  let L := (limit ι N d k:ℝ)
  have hl : 0≤L := Nat.cast_nonneg _
  let θ := min ε (1/(L+1))
  have h : 0<θ := by unfold θ;positivity
  have e : θ*(L+1)≤1 := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨θ,h,min_le_left _ _,by change θ*L≤1;linarith⟩

theorem feasible (ι : Type) [Fintype ι] [DecidableEq ι] (N d k h : ℕ)
    (e : β<α) (he : 0<ε) (carry : α*κ+1 ≤ ((N+2:ℕ):ℝ))
    (hc : 0≤C) (hf : 1≤M) (ha : 0≤A) (hd : 0≤D)
    (hκ : 20*(1+D)<κ) (hb : 100*(1+C+((N+2:ℕ):ℝ)) ≤ B) :
    ∃ (p : Bootstrap.Parameters) (θ : ℝ), Margins ι p N d k h α β θ ∧
      p.κ=κ ∧ p.B=B ∧ p.C=C ∧ p.F=M ∧ p.A=A ∧ p.d=D ∧ 0<θ ∧ θ≤ε := by
  obtain ⟨θ,ht,hθ,hs⟩ := choose_low ι N d k ε he
  let Q := ((N+2:ℕ):ℝ)
  let G := C+2+(2*(B+C+2*Q+20)+1)
  have h₀ : -θ < 0 := neg_neg_of_pos ht
  have all := (enough_order h₀ G 1).and ((enough_order e B h).and
    ((enough_order h₀ B h).and (enough_order (by norm_num : (1:ℝ)/10<1/3) G h)))
  obtain ⟨n,hn⟩ := eventually_atTop.mp all
  obtain ⟨p,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,h₉,hε,hmin⟩ :=
    Bootstrap.feasible_parameters (Cut.offset ι 1) (n+1) hc
      (show 0≤Q by unfold Q;positivity) hf ha hd ht hκ hb
  obtain ⟨a,b,c,l⟩ := hn (p.r₀-1) (by omega)
  have hg : p.gross=G := by rw [Bootstrap.Parameters.gross,h₃,h₉]
  refine ⟨p,θ,⟨⟨h₄,h₈.ge,hε,hs,by rwa [hg],by rwa [h₁]⟩,by rwa [h₂],by rwa [h₂],
    by rwa [hg],e⟩,h₁,h₂,h₃,h₅,h₆,h₇,ht,hθ⟩

end HaefligerThurston.Fourier.Tower
