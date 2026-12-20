import FourierMixScale

/-!
# Fine as well as coarse local path control

The arithmetic is the same at both exponents, with the basic time
factor common to the whole ordered path.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Prefix.Graded AffinePlot.Sheets
open Wall Wall.Tuples.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {a b : Actual ι} {f : Bool} {z : Profile} {P : Wall.Price}

namespace Guard
variable (h : Guard s U z P D)

lemma distance (u : h.scale.near i true a a)
    (v : Walk (h.scale.near i f) a b l) (hi : i≤D) :
    Entry s U (z.level i) (z.len i) b ∧
    Prefix.Torus.Near (l*(rate s f*s.bound (z.level i))) (action (pick a)) (action (pick b)) := by
  induction v with
  | nil x =>
    exact ⟨(u hi).left,fun _ => by rw [Nat.cast_zero,zero_mul,sub_self,norm_zero]⟩
  | @next x y w l a v ih =>
    have e : Edge s U (z.level i) (z.len i) f x y :=
      a.elim (fun t => t hi) (fun t => (t hi).symm)
    obtain ⟨u,r⟩ := ih (fun _ => e.right.self)
    refine ⟨u,(e.close.trans r).mono ?_⟩
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]

theorem path (e : l≤2*h.scale.price.w i+2) (u : h.scale.near i true a a)
    (v : Walk (h.scale.near i f) a b l) : h.scale.near (i+1) f a b := by
  intro hi
  obtain ⟨t,r⟩ := h.distance u v (by omega)
  have hd : (l:ℝ) ≤ s.bound (z.level i) :=
    (Nat.cast_le.mpr e).trans (h.walk _ hi)
  refine ⟨(u (by omega)).left.mono (z.inc (Nat.le_succ _)) (z.longer i),
    t.mono (z.inc (Nat.le_succ _)) (z.longer i),r.mono ?_⟩
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (rate_pos _ _).le
  apply (mul_le_mul_of_nonneg_right hd (s.nn _)).trans
  rw [←sq]
  apply le_trans _ (s.bound_mono (z.step i))
  rw [s.bound_next]
  exact pow_le_pow_right₀ (by linarith [s.big (z.level i)]) (Center.exponent_large s)

theorem fine_path (h : Guard s U z P D) :
    ∀ {k n : ℕ} {a b : Actual ι}, n ≤ 2*h.scale.price.w k+2 →
    h.scale.near k true a a → Walk (h.scale.near k true) a b n →
    h.scale.near (k+1) true a b := fun e u v => h.path e u v

end Guard
end HaefligerThurston.Fourier.Tower.Mix
