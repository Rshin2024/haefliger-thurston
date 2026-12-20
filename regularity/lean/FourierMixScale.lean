import FourierMixEdge

/-!
# A finite depth Bridge scale on the actual torus group

Each link of a local component costs only its diameter. No word of
length proportional to the size of the component is constructed.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets
open Wall Wall.Tuples.Bridge

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius}
  {n k j K M l i D : ℕ} {s : Schedule ι H n} {U : Set (Lifts ι)}
  {a b c : Actual ι} {f : Bool}

structure Profile where
  level : ℕ → ℕ
  len : ℕ → ℕ
  step : ∀ i, level i+1 ≤ level (i+1)
  double : ∀ i, 2*len i ≤ len (i+1)
  one : ∀ i, 1 ≤ len i

namespace Profile
variable (z : Profile)

lemma inc : Monotone z.level := monotone_nat_of_le_succ fun i => (Nat.le_succ _).trans (z.step i)

lemma longer (i : ℕ) : z.len i ≤ z.len (i+1) :=
  (Nat.le_mul_of_pos_left _ (by decide)).trans (z.double i)

lemma grows : Monotone z.len := monotone_nat_of_le_succ z.longer

def near (s : Schedule ι H n) (U : Set (Lifts ι)) (D i : ℕ) (f : Bool) (a b : Actual ι) :=
  i ≤ D → Edge s U (z.level i) (z.len i) f a b

end Profile

variable {z : Profile} {P : Wall.Price}

structure Guard (s : Schedule ι H n) (U : Set (Lifts ι)) (z : Profile) (P : Wall.Price)
    (D : ℕ) : Prop where
  signed : Signed U
  safe : Safe s U (z.level D) (z.len D)
  walk : ∀ i, i < D → ((2*P.w i+2:ℕ):ℝ) ≤ s.bound (z.level i)

lemma Edge.walk (h : z.near s U D i true a a)
    (v : Walk (z.near s U D i false) a b l) (hi : i≤D) :
    Entry s U (z.level i) (z.len i) b ∧
    Near (l*(s.t*s.bound (z.level i))) (action (pick a)) (action (pick b)) := by
  induction v with
  | nil x =>
    exact ⟨(h hi).left,fun _ => by rw [Nat.cast_zero,zero_mul,sub_self,norm_zero]⟩
  | @next x y w l a v ih =>
    have e : Edge s U (z.level i) (z.len i) false x y :=
      a.elim (fun t => t hi) (fun t => (t hi).symm)
    obtain ⟨u,r⟩ := ih (fun _ => e.right.self)
    refine ⟨u,(e.close.trans r).mono ?_⟩
    change s.t*_+_ ≤ _
    rw [Nat.cast_succ,add_mul,one_mul,add_comm]

namespace Guard
variable (h : Guard s U z P D)

lemma at_level (h : Guard s U z P D) (hi : i≤D) : Safe s U (z.level i) (z.len i) :=
  h.safe.mono (z.inc hi) (z.grows hi)

lemma reserve (h : Guard s U z P D) (hi : i<D) (e : l ≤ 2*P.w i+2) :
    l*(s.t*s.bound (z.level i)) ≤ s.t*s.bound (z.level (i+1)) := by
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ s.pos.le
  apply (mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr e).trans (h.walk _ hi)) (s.nn _)).trans
  rw [←sq]
  apply le_trans _ (s.bound_mono (z.step i))
  rw [s.bound_next]
  exact pow_le_pow_right₀ (by linarith [s.big (z.level i)]) (Center.exponent_large s)

def scale (h : Guard s U z P D) : Scale (Actual ι) where
  price := P
  near := z.near s U D
  unit i _ := (Entry.one s U _ _).self
  symm v hi := (v hi).symm
  self v hi := (v hi).left.self
  weak v hi := (v hi).weak
  mono e v hi := (v (e.trans hi)).mono (z.inc e) (z.grows e)
  inv {k} _ _ _ v hi := (v (by omega)).inv h.signed (h.at_level hi) (z.step k) (z.longer k)
  mul {k} _ _ _ _ _ v w hi := (v (by omega)).mul (w (by omega)) (h.at_level hi)
    (z.step k) (z.double k)
  path {k} _ _ _ e a v hi := by
    obtain ⟨u,r⟩ := Edge.walk a v (by omega)
    exact ⟨(a (by omega)).left.mono (z.inc (Nat.le_succ _)) (z.longer k),
      u.mono (z.inc (Nat.le_succ _)) (z.longer k),r.mono (h.reserve hi e)⟩

lemma active (hi : i≤D) : h.scale.near i f a b ↔ Edge s U (z.level i) (z.len i) f a b :=
  ⟨fun v => v hi,fun v _ => v⟩

lemma off (hi : D < i) : h.scale.near i f a b := fun u => False.elim (hi.not_ge u)

end Guard
end HaefligerThurston.Fourier.Tower.Mix
