import FourierTowerMargins
/-!
# The local-to-global interface of the refinement calculation

A state carries arbitrary chain data, an incoming family of small
relative vertices, old actors, and a register of previously introduced
motions. The one-step conclusion specifies the new register by inclusion.
In particular the small first derivative condition on long products
is proved from the age count, and does not need to be reasserted.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real AffinePlot.Sheets
open scoped Topology ContDiff
universe v

structure Problem (ι : Type) [Fintype ι] (D : Type v) where
  valid : ℕ → D → Prop
  link : ℕ → D → D → Prop
  tiny : D → Set (Lifts ι)
  old : D → Set (Lifts ι)
  history : D → ℕ → Set (Lifts ι)
  motion : ℕ → D → D → Set (Lifts ι)

variable {ι : Type} [Fintype ι] {D : Type v} {p : Bootstrap.Parameters}
  {N d k h A i : ℕ} {α β θ δ : ℝ}

def seedClock (a : Bootstrap.Seed p D) : Clock Unit where
  κ := p.κ
  stretch := stretch p
  first _ := a.T₀
  unit _ := by linarith [a.large]
  proper _ := Set.toFinite _

def time (a : Bootstrap.Seed p D) (i : ℕ) := p.κ^i*a.T₀

lemma time_start (a : Bootstrap.Seed p D) : time a 0 = a.T₀ := by simp [time]

lemma time_mono (a : Bootstrap.Seed p D) : Monotone (time a) :=
  (a.view a.start).time_mono

lemma time_pos (a : Bootstrap.Seed p D) (i : ℕ) : 0<time a i :=
  (a.view a.start).time_pos i

lemma view_M {a : Bootstrap.Seed p D} {s : Bootstrap.Stage D} (hz : i=0 → s=a.start) :
    (a.view s).M i = s.M := by
  by_cases e : i=0
  · subst i;rw [hz rfl];simp [Bootstrap.Seed.view,Bootstrap.Seed.asTower]
  · simp [Bootstrap.Seed.view,Bootstrap.Seed.asTower,e]

namespace Problem
variable (P : Problem ι D)

def Covered (A : ℕ) (s : D) :=
  ∀ g ∈ P.old s, Actor (fun q : Row Unit => P.history s q.2) () A g

def Measured (p : Bootstrap.Parameters) (s : Bootstrap.Stage D) :=
  ∀ g ∈ P.old s.payload ∪ P.tiny s.payload, ∀ r, p.r₀≤r → torusGauge g r ≤ s.M r

structure Input (a : Bootstrap.Seed p D) (A : ℕ) (α : ℝ)
    (i : ℕ) (s : Bootstrap.Stage D) : Prop where
  valid : P.valid i s.payload
  ages : P.Covered A s.payload
  norms : P.Measured p s
  fine : ∀ g ∈ P.tiny s.payload, torusGauge g 1 ≤ exp (-α*time a i)
  prior : ∀ j, ∀ g ∈ P.history s.payload j,
    j < i ∧ torusGauge g 1 ≤ exp (-(time a j)/3)

structure Low (a : Bootstrap.Seed p D) (h : ℕ) (β θ δ : ℝ)
    (i : ℕ) (s : Bootstrap.Stage D) : Prop where
  chart : ∀ g ∈ P.old s.payload, torusGauge g 1 ≤ δ
  old : ∀ g ∈ P.old s.payload, ∀ r ≤ h+1, torusGauge g r ≤ exp (θ*time a i)
  fine : ∀ g ∈ P.tiny s.payload, ∀ r ≤ h+1, torusGauge g r ≤ exp (-β*time a i)

structure Output (a : Bootstrap.Seed p D) (A : ℕ)
    (i : ℕ) (s t : Bootstrap.Stage D) : Prop where
  valid : P.valid (i+1) t.payload
  link : P.link i s.payload t.payload
  ages : P.Covered A t.payload
  norms : P.Measured p t
  fine : ∀ g ∈ P.tiny t.payload, torusGauge g 1 ≤ exp (-(p.N-1)*time a i)
  prior : ∀ j, ∀ g ∈ P.history t.payload j,
    g ∈ P.history s.payload j ∨ (j=i ∧ g ∈ P.motion i s.payload t.payload)
  low : ∀ g ∈ P.motion i s.payload t.payload, torusGauge g 1 ≤ exp (-(time a i)/3)
  high : ∀ g ∈ P.motion i s.payload t.payload, ∀ r, p.r₀≤r →
    torusGauge g r ≤ (a.view s).upper i r

namespace Input
variable {P} {a : Bootstrap.Seed p D} {s : Bootstrap.Stage D} (u : P.Input a A α i s)
include u

lemma chart (hd : 0<δ) (hb : Budget A δ a.T₀) (g : Lifts ι) (hg : g ∈ P.old s.payload) :
    torusGauge g 1 ≤ δ := by
  obtain ⟨l,hl,rfl⟩ := u.ages g hg
  have h := hl.budget (seedClock a) (r:=1) (show (0:ℝ)<1/3 by norm_num) zero_le_one
    (fun j x hx => by
      rw [one_mul]
      change _ ≤ exp (-(1/3)*time a j)
      exact (u.prior j x hx).2.trans_eq (by ring_nf))
  have e := (first_product _).trans (exp_le_exp.mpr (h.trans hb))
  rw [exp_log (by positivity)] at e
  linarith

lemma prepare [DecidableEq ι] (v : Margins ι p N d k h α β θ)
    (hd : 0<δ) (hu : δ≤1) (hb : Budget A δ a.T₀) (ht : Early p α β θ a.T₀)
    (hz : i=0 → s=a.start) (ok : (a.view s).Ready i) :
    P.Low a h β θ δ i s := by
  have old := u.chart hd hb
  have hp := p.orderLarge
  have h₀ : a.T₀ ≤ time a i := (time_start a).symm.le.trans (time_mono a (Nat.zero_le _))
  have h₁ : s.M p.r₀ ≤ exp (p.B*time a i) := by
    have e := ok.base.2.2.1
    rw [view_M hz] at e
    exact e
  have bound (g) (hg : g ∈ P.old s.payload ∪ P.tiny s.payload) :
      torusGauge g (p.r₀-1+1) ≤ exp (p.B*time a i) := by
    rw [Nat.sub_add_cancel (by omega : 1≤p.r₀)]
    exact (u.norms g hg _ le_rfl).trans h₁
  have e : -θ<0 := by linarith [p.εpos,v.radius]
  refine ⟨old,fun g hg => ?_,fun g hg => ?_⟩
  · have hlow : torusGauge g 1 ≤ exp (-(0:ℝ)*time a i) := by
      rw [neg_zero,zero_mul,exp_zero];exact (old g hg).trans hu
    simpa only [neg_neg] using all_lower e (time_pos a i).le v.old (ht.old.mono e h₀) hlow
      (bound g (Or.inl hg))
  · exact all_lower v.margin (time_pos a i).le v.incoming
      (ht.fine.mono v.margin h₀) (u.fine g hg) (bound g (Or.inr hg))

lemma advance [DecidableEq ι] (v : Margins ι p N d k h α β θ)
    {t : Bootstrap.Stage D} (b : P.Output a A i s t) : P.Input a A α (i+1) t := by
  refine ⟨b.valid,b.ages,b.norms,fun g hg => ?_,fun j g hg => ?_⟩
  · apply (b.fine g hg).trans
    rw [Real.exp_le_exp,show time a (i+1) = p.κ*time a i from (a.view s).geometric i]
    have he : α*p.κ ≤ p.N-1 := by rw [v.precision];linarith [v.carry]
    linarith [mul_le_mul_of_nonneg_right he (time_pos a i).le]
  · rcases b.prior j g hg with e|⟨rfl,e⟩
    · exact ⟨Nat.lt_succ_of_lt (u.prior j g e).1,(u.prior j g e).2⟩
    · exact ⟨Nat.lt_succ_self _,b.low _ e⟩

end Input
end Problem
end HaefligerThurston.Fourier.Tower
