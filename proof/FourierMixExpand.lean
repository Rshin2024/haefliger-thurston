import FourierMixReady
/-!
# A second comparison with zero time padding and a larger frequency box

Every generated flow remains exactly the same map. Its outliers in the
first calculation are ordinary modes of the enlarged comparison. The
second box has radius only a dimension-dependent multiple of H.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Upgrade

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H J : Radius}
  {n k j K M l i D p m : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {d : Schedule ι J m} {g : Lifts ι}
  {t : Bootstrap.Parameters} {X : Bootstrap.Tower t}

structure Wide (s : Schedule ι H n) (k : ℕ) (d : Schedule ι J m) : Prop where
  grades : n ≤ m
  time : d.t = s.t
  full : d.h = H.val
  price : s.bound k ≤ d.R

lemma Generated.expand (u : Generated s k g) (a : Wide s k d) : Generated d 0 g := by
  obtain ⟨x,hx,rfl⟩ := u
  let y := Stage.pad a.grades x
  have he := pad_effective a.grades s.pos.le (s.nn k) hx
  have hh : H.val ≤ J.val := a.full.symm.le.trans d.limits.outer
  let z : F ι J m := ⟨y.jet,fun b hb => (y.valid.layer b hb).mono
    (mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)),y.valid.outside⟩
  refine ⟨z,?_,?_⟩
  · rw [d.rad_zero,a.full,d.bound_zero,a.time]
    have e := (he.enlarge s.pos.le a.price).fits
    exact fun i b hb => ⟨(e i b hb).1,(e i b hb).2.1,(z.valid.layer _ hb).vanish i⟩
  · apply action_injective ι
    rw [action_flow,action_flow,a.time]
    exact congrArg omega (pad_field a.grades s.t x).symm

lemma Word.expand (u : Word s U k K g) (a : Wide s k d) : Word d U 0 K g := by
  obtain ⟨w,hw,hf,rfl⟩ := u
  exact ⟨_,hw,fun f h => (hf f h).imp_right (fun e => e.expand a),rfl⟩

variable [Nonempty ι]

omit [DecidableEq ι] in
lemma factor_one (ι : Type) [Fintype ι] [Nonempty ι] : 1 ≤ Mix.factor ι := by
  simpa [room] using (room_ge (ι:=ι) 0 0)

def box (ι : Type) [Fintype ι] [Nonempty ι] (H : Radius) : Radius :=
  ⟨Mix.factor ι * H.val,one_le_mul_of_one_le_of_one_le (factor_one _) H.property⟩

def enlargeBy (ι : Type) [Fintype ι] [DecidableEq ι] (n k : ℕ) :=
  Fourier.exponent ι n ^ k + (⌈Mix.factor ι⌉₊ + 1)

omit [Nonempty ι] in
lemma broad_large (s : Schedule ι H n) (k : ℕ) : s.bound k ≤ s.R^enlargeBy ι n k :=
  pow_le_pow_right₀ (by linarith [s.limits.large]) (Nat.le_add_right _ _)

lemma box_le (s : Schedule ι H n) (k : ℕ) :
    (box ι H).val ≤ s.R^enlargeBy ι n k := by
  have hf : Mix.factor ι ≤ s.R^⌈Mix.factor ι⌉₊ := (Nat.le_ceil _).trans
    ((by exact_mod_cast (Nat.lt_two_pow_self (n:=⌈Mix.factor ι⌉₊)).le :
      (⌈Mix.factor ι⌉₊:ℝ) ≤ (2:ℝ)^⌈Mix.factor ι⌉₊).trans
      (pow_le_pow_left₀ (by norm_num) s.limits.large _))
  have h := mul_le_mul hf s.limits.allowance (zero_le_one.trans H.property)
    ((zero_le_one.trans (factor_one _)).trans hf)
  rw [←pow_succ] at h
  exact h.trans (pow_le_pow_right₀ (by linarith [s.limits.large]) (Nat.le_add_left _ _))

def broad (s : Schedule ι H n) (k : ℕ) : Schedule ι (box ι H) (order n 1) where
  t := s.t
  h := H.val
  R := s.R^enlargeBy ι n k
  limits := ⟨s.pos,s.unit,H.property,le_mul_of_one_le_left
    (zero_le_one.trans H.property) (factor_one ι),box_le s k,(s.big k).trans (broad_large s k)⟩
  sym := ∅

lemma is_wide (s : Schedule ι H n) (k : ℕ) : Wide s k (broad s k) :=
  ⟨order_ge _ _,rfl,rfl,broad_large _ _⟩

lemma broad_fit (s : Schedule ι H n) (k : ℕ) :
    room ι (order n 1) 0*(broad s k).h ≤ (box ι H).val := by
  rw [room,pow_zero,mul_one];exact le_rfl

lemma broad_mesh (a : Mesh X i s) (e : accuracy X i ≤ s.t^((n+2)*2)) (k : ℕ) :
    Mesh X i (broad s k) := by
  refine ⟨a.rad.trans s.limits.outer,?_⟩
  rw [order_eq];exact e

def broadCost (ι : Type) [Fintype ι] [DecidableEq ι] (n k K : ℕ) :=
  enlargeBy ι n k * Fourier.exponent ι (order n 1) ^ (next ι (order n 1) 0 K+1)

lemma broad_live (e : s.t*s.R^broadCost ι n k K ≤ 1) :
    (broad s k).Live (next ι (order n 1) 0 K) := by
  rw [broadCost,pow_mul] at e;exact e

end HaefligerThurston.Fourier.Tower.Mix
