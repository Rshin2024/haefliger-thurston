import FourierTowerResult

/-!
# Mixed words in old lifts and exact finite-symbol flows

The old alphabet includes both signs. The sign of a generated flow is
handled by negating its whole graded field, including outlying modes.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Mix
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k j K M : ℕ}
  {s : Schedule ι H n} {U : Set (Lifts ι)} {g h : Lifts ι}

def Generated (s : Schedule ι H n) (k : ℕ) (g : Lifts ι) :=
  ∃ x : F ι H n, Stage.Bound (n+2) s.t (s.rad k) (s.bound k) x ∧ g = flow s.t x

def Letter (s : Schedule ι H n) (U : Set (Lifts ι)) (k : ℕ) (g : Lifts ι) :=
  g ∈ U ∨ Generated s k g

def Word (s : Schedule ι H n) (U : Set (Lifts ι)) (k K : ℕ) (g : Lifts ι) :=
  ∃ w : List (Lifts ι), w.length ≤ K ∧ (∀ f ∈ w, Letter s U k f) ∧ w.prod = g

structure Point (s : Schedule ι H n) (U : Set (Lifts ι)) (k K : ℕ) (g : Lifts ι) : Prop where
  word : Word s U k K g
  small : Near (s.t * s.bound k) (action g) id
  symm : commutes s.sym (action g)

def Signed (U : Set (Lifts ι)) := ∀ g ∈ U, g⁻¹ ∈ U

omit [DecidableEq ι] in
lemma reverse_flow (t : ℝ) (x : F ι H n) :
    (flow t x)⁻¹ = flow t (⟨-x.jet,x.valid.neg⟩ : F ι H n) := by
  symm
  apply eq_inv_of_mul_eq_one_left
  apply action_injective ι
  rw [action_mul,action_one,action_flow,action_flow]
  funext y
  change omega (Torus.total t (n+2) (-x.jet)) (omega (Stage.field t x) y) = y
  rw [total_neg]
  exact (Stage.regular t x).inverse y

lemma Generated.mono (u : Generated s k g) (e : k ≤ j) : Generated s j g := by
  obtain ⟨x,hx,rfl⟩ := u
  exact ⟨x,widen_bound (s.rad_mono e) s.pos.le (s.bound_mono e) hx,rfl⟩

lemma Generated.inv (u : Generated s k g) : Generated s k g⁻¹ := by
  obtain ⟨x,hx,rfl⟩ := u
  exact ⟨⟨-x.jet,x.valid.neg⟩,(effective hx).negative.fits,reverse_flow _ _⟩

lemma Letter.mono (u : Letter s U k g) (e : k≤j) : Letter s U j g :=
  u.imp_right (fun a => a.mono e)

lemma Letter.inv (u : Letter s U k g) (e : Signed U) : Letter s U k g⁻¹ :=
  u.imp (e g) Generated.inv

lemma Word.one (s : Schedule ι H n) (U : Set (Lifts ι)) (k K : ℕ) :
    Word s U k K 1 := ⟨[],Nat.zero_le _,fun _ h => False.elim (List.not_mem_nil h),rfl⟩

lemma Letter.word (u : Letter s U k g) (e : 1≤K) : Word s U k K g :=
  ⟨[g],e,by simpa using u,by simp⟩

lemma Word.mono (u : Word s U k K g) (e : k≤j) (a : K≤M) : Word s U j M g := by
  obtain ⟨w,hw,hp,rfl⟩ := u
  exact ⟨w,hw.trans a,fun f hf => (hp f hf).mono e,rfl⟩

lemma Word.mul (u : Word s U k K g) (v : Word s U k M h) : Word s U k (K+M) (g*h) := by
  obtain ⟨w,hw,hp,rfl⟩ := u
  obtain ⟨l,hl,hq,rfl⟩ := v
  exact ⟨w++l,by rw [List.length_append];omega,
    fun f hf => (List.mem_append.mp hf).elim (hp f) (hq f),List.prod_append⟩

lemma Word.inv (u : Word s U k K g) (e : Signed U) : Word s U k K g⁻¹ := by
  obtain ⟨w,hw,hp,rfl⟩ := u
  refine ⟨w.reverse.map (·⁻¹),by simpa,?_,?_⟩
  · intro f hf
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
    exact (hp _ (List.mem_reverse.mp hx)).inv e
  · clear hw hp
    induction w with
    | nil => simp
    | cons x w ih =>
      rw [List.reverse_cons,List.map_append,List.prod_append,List.prod_cons,mul_inv_rev,ih]
      simp

lemma Point.mono (u : Point s U k K g) (e : k≤j) (a : K≤M) : Point s U j M g :=
  ⟨u.word.mono e a,u.small.mono (mul_le_mul_of_nonneg_left (s.bound_mono e) s.pos.le),u.symm⟩

end HaefligerThurston.Fourier.Tower.Mix
