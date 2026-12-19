import FourierMixWitness
/-!
# Canonical admission of bounded mixed words

Only the whole product must be in the coarse chart. The remaining raw
word enters that chart after the conjugate flows have been removed.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k j K M i : ℕ}
  {s : Schedule ι H n} {U : Set (Lifts ι)} {g h : Lifts ι}
  {p : Bootstrap.Parameters} {X : Bootstrap.Tower p}

lemma Old.witness (u : Old U K g) (a : Account X i U K) (b : Mesh X i s)
    (e : Near (s.t*s.bound k) (action g) id) :
    Witness s (k+seed ι n) g := by
  let P := select (X.L i:ℝ) (AffinePlot.Sheets.displacement g)
  let F := s.t⁻¹ • P
  have hp : Cube (s.rad k) F := by
    have he := s.rad_mono (Nat.zero_le k)
    rw [s.rad_zero] at he
    exact Taylor.scalar_cube ((select_cube (zero_le_one.trans (X.L_ge i)) _).mono (b.rad.trans he)) _
  have hm (j l) : ‖modes F j l‖ ≤ s.bound k := by
    rw [show F = s.t⁻¹ • P from rfl,modes_scale,norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr s.pos.le)]
    exact (mul_le_mul_of_nonneg_left (select_mon _ e.small j l) (inv_nonneg.mpr s.pos.le)).trans_eq
      (inv_mul_cancel_left₀ s.pos.ne' _)
  have he : Near (s.t^(n+2)*s.bound k) (action g) (id+s.t • F) := by
    intro x
    rw [show F = s.t⁻¹ • P from rfl,smul_inv_smul₀ s.pos.ne',Pi.add_apply,←sub_sub]
    exact ((ordinary a.ok a.offset (a.prefix u).2 x).value).trans
      (b.tight.trans (le_mul_of_one_le_right (pow_nonneg s.pos.le _) (by linarith [s.big k])))
  have hv := ((uniform_start ι n).choose_spec _ _ _ _ (s.range k) _ _ hp hm he).1
  exact ⟨_,widen s.pos.le (s.rad_mono (Nat.le_add_right _ _)) (growth s k _) hv⟩

variable [Nonempty ι]

theorem Word.witness (u : Word s U k K g) (a : Account X i U K) (b : Mesh X i s)
    (hr : room ι n k*s.h ≤ H.val) (ht : s.Live (next ι n k K))
    (small : Near (s.t*s.bound k) (action g) id) : Witness s (next ι n k K) g := by
  obtain ⟨l,y,hl,hf,hy,rfl⟩ := u.collect
  have he : s.Live (run ι n k K) := s.live_mono (by unfold next;omega) ht
  have e : s.Live (k+turn ι n) := s.live_mono (by unfold run;omega) he
  have hv : k+turn ι n+l.length ≤ run ι n k K := Nat.add_le_add_left hl _
  have hw := (Witness.product l (fun g hg => (hf _ hg).witness a b hr e)
    (s.live_mono hv he)).mono hv
  have h := hy.witness a b (hw.residual (by unfold run;omega) small)
  exact (hw.mono (by omega : run ι n k K ≤ run ι n k K+1+seed ι n)).mul h
    (s.live_mono (Nat.le_succ _) ht)

theorem Point.witness (u : Point s U k K g) (a : Account X i U K) (b : Mesh X i s)
    (hr : room ι n k*s.h ≤ H.val) (ht : s.Live (next ι n k K)) : Witness s (next ι n k K) g :=
  u.word.witness a b hr ht u.small

theorem Point.coherent (u : Point s U k K g) (v : Point s U k K h)
    (a : Account X i U K) (b : Mesh X i s)
    (hr : room ι n k*s.h ≤ H.val) (ht : s.Live (next ι n k K))
    (q : Near (s.t^(n+2)*s.bound k) (action g) (action h)) :
    s.Coherent (torus ι) (next ι n k K+1) ((torus ι).ρ g) ((torus ι).ρ h) := by
  obtain ⟨J,hJ⟩ := u.witness a b hr ht
  obtain ⟨L,hL⟩ := v.witness a b hr ht
  exact s.individual _ ht hJ hL u.symm v.symm (q.mono
    (mul_le_mul_of_nonneg_left (s.bound_mono (origin_le _ _ _ _)) (pow_nonneg s.pos.le _)))

theorem Point.pair (u : Point s U k K g) (v : Point s U k K h)
    (a : Account X i U K) (b : Mesh X i s)
    (hr : room ι n k*s.h ≤ H.val) (ht : s.Live (next ι n k K))
    (q : Near (s.t^(n+2)*s.bound k) (action g) (action h)) :
    s.ActualPair (torus ι) (next ι n k K+1) ((torus ι).ρ g) ((torus ι).ρ h) :=
  s.coherent_actual _ (u.coherent v a b hr ht q)

end HaefligerThurston.Fourier.Tower.Mix
