import FourierMixLocal
/-!
# The local calculus on the adaptive tower clock

The two cutoff constraints and the clock constraint involve constants
chosen before the current radius, local component widths and old maps.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples Wall.Tuples.Bridge HaefligerThurston.Refinement.Tuples
open Center Center.StageData

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {H : Radius}
  {n k j K M l i D p m : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {z : Profile} {P : Wall.Price} {θ : ℝ} {c : ℕ → ℝ}
  {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}

omit [DecidableEq ι] [Nonempty ι] in
lemma mesh (ok : X.Ready i) (e : t.ε≤θ) (hr : t.N = ((n+2:ℕ):ℝ)) (S : Set (Space ι)) :
    Mesh X i (schedule n ok e S) := by
  refine ⟨le_rfl,?_⟩
  rw [accuracy_pow hr]
  exact pow_le_pow_of_le_one (scale_pos _ _).le (scale_one _ _) (by omega)

omit [DecidableEq ι] [Nonempty ι] in
lemma cover_room (ok : X.Ready i) (e : t.ε≤θ) (h : room ι n k ≤ t.F) (S : Set (Space ι)) :
    room ι n k*(schedule n ok e S).h ≤ (Tower.radius X i).val :=
  (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)).trans (Nat.le_ceil _)

theorem ready (ok : X.Ready i) (e : t.ε≤θ) (hr : t.N = ((n+2:ℕ):ℝ))
    (hs : Cut.offset ι 0 ≤ t.s) (u : Recipe ι n p z) (signed : Signed U)
    (a : Raw X i (2*z.len D) c U) (h : room ι n (z.level D) ≤ t.F)
    (clock : θ*cost ι n (z.level D) (z.len D) ≤ 1)
    (price : reserved ι n p z D (X.H i) ≤ P.w 0)
    (walk : ((2*P.w D+2:ℕ):ℝ) ≤ Tower.allowance X i θ) :
    Permit (schedule n ok e ∅) U z P D p := by
  let s := schedule n ok e (∅ : Set (Space ι))
  have ht : s.t*s.R^cost ι n (z.level D) (z.len D) ≤ 1 := paid_clock _ _ clock
  refine ⟨⟨signed,safe_of_raw a ht,?_⟩,u,rfl,(safe_clock ht).1,
    ⟨t,X,i,⟨ok,hs,2*z.len D,c,by omega,a⟩,mesh ok e hr ∅⟩,cover_room ok e h ∅,?_⟩
  · intro k hk
    have h₀ := s.bound_mono (Nat.zero_le (z.level k))
    rw [s.bound_zero] at h₀
    exact (Nat.cast_le.mpr (Nat.add_le_add_right (Nat.mul_le_mul_left _ (P.mono hk.le)) _)).trans
      (walk.trans h₀)
  · change reserved ι n p z D ⌈(X.H i:ℝ)⌉₊ ≤ _
    rwa [Nat.ceil_natCast]

omit [Nonempty ι] in
lemma Guard.activate {D : ℕ} (u : Guard s U z P D) {g h : Lifts ι} {f : Bool}
    (hi : i≤D) (hg : Word s U (z.level i) (z.len i) g)
    (hh : Word s U (z.level i) (z.len i) h)
    (q : Near (rate s f*s.bound (z.level i)) (action g) (action h)) :
    u.scale.near i f ((torus ι).ρ g) ((torus ι).ρ h) := by
  obtain ⟨a,b⟩ := Entry.of_word hg (u.at_level hi) rfl
  obtain ⟨c,d⟩ := Entry.of_word hh (u.at_level hi) rfl
  exact (u.active hi).mpr ⟨a,c,by rw [b,d];exact q⟩

omit [Nonempty ι] in
lemma Guard.start (u : Guard s U z P D) {g h : Lifts ι} {f : Bool} (hg : g∈U) (hh : h∈U)
    (q : Near (rate s f*s.R) (action g) (action h)) :
    u.scale.near 0 f ((torus ι).ρ g) ((torus ι).ρ h) := by
  have e := s.bound_mono (Nat.zero_le (z.level 0))
  rw [s.bound_zero] at e
  exact u.activate (Nat.zero_le _) (Letter.word (.inl hg) (z.one _))
    (Letter.word (.inl hh) (z.one _)) (q.mono (mul_le_mul_of_nonneg_left e (rate_pos _ _).le))

end HaefligerThurston.Fourier.Tower.Mix
