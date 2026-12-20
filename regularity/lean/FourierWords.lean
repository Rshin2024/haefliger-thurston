import FourierOutput
/-!
# Retaining the actual input letters throughout algebra transfer

A new letter is a time-one flow of an admissible formal field. At depth
k every actual occurrence is a product of at most 2^k original and new
letters. The input set can include inverses when needed.
-/
noncomputable section
namespace HaefligerThurston.Fourier.Schedule
open Smooth Prefix Prefix.Graded Prefix.Torus AffinePlot.Sheets Wall.Tuples

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n k j : ℕ}
    {G : Type} [Monoid G] (s : Schedule ι H n) (π : Projection ι G) (raw : Set G)
    {x : F ι H n} {a b : G}

def Letter (k : ℕ) (g : G) := g ∈ raw ∨
  ∃ x : F ι H n, Stage.Bound (n+2) s.t (s.rad k) (s.bound k) x ∧
    supported s.sym x ∧ g = π.evaluate s.t x

def Word (k : ℕ) (g : G) :=
  ∃ l : List G, l.length ≤ 2^k ∧ (∀ a ∈ l, s.Letter π raw k a) ∧ l.prod = g

def Recorded (k : ℕ) (g : G) := s.Live k → s.Word π raw k g

lemma letter_mono (e : k≤j) (u : s.Letter π raw k a) : s.Letter π raw j a := by
  rcases u with h|⟨x,h,g,hx⟩
  · exact Or.inl h
  exact Or.inr ⟨x,widen_bound (s.rad_mono e) s.pos.le (s.bound_mono e) h,g,hx⟩

lemma word_mono (e : k≤j) (u : s.Word π raw k a) : s.Word π raw j a := by
  obtain ⟨l,hl,hf,hp⟩ := u
  exact ⟨l,hl.trans (Nat.pow_le_pow_right (by decide) e),fun c hc =>
    s.letter_mono π raw e (hf c hc),hp⟩

lemma word_mul (u : s.Word π raw k a) (v : s.Word π raw k b) :
    s.Word π raw (k+1) (a*b) := by
  obtain ⟨l,hl,hf,hp⟩ := u
  obtain ⟨m,hm,hg,hq⟩ := v
  refine ⟨l++m,?_,fun c hc => s.letter_mono π raw (Nat.le_succ k) ?_,?_⟩
  · rw [List.length_append,pow_succ,mul_two]
    exact Nat.add_le_add hl hm
  · exact (List.mem_append.mp hc).elim (hf c) (hg c)
  · rw [List.prod_append,hp,hq]

lemma recorded_mono (e : k≤j) (u : s.Recorded π raw k a) : s.Recorded π raw j a :=
  fun h => s.word_mono π raw e (u (s.live_mono e h))

lemma recorded_mul (u : s.Recorded π raw k a) (v : s.Recorded π raw k b) :
    s.Recorded π raw (k+1) (a*b) :=
  fun h => s.word_mul π raw (u (s.live_mono (Nat.le_succ _) h)) (v (s.live_mono (Nat.le_succ _) h))

lemma recorded_one (k : ℕ) : s.Recorded π raw k 1 :=
  fun _ => ⟨[],Nat.zero_le _,fun _ h => False.elim (List.not_mem_nil h),rfl⟩

lemma recorded_single (u : s.Live k → s.Letter π raw k a) : s.Recorded π raw k a :=
  fun h => ⟨[a],Nat.one_le_pow _ _ (by decide),fun _ he => (List.mem_singleton.mp he).symm ▸
    u h,by simp⟩

lemma recorded_raw (k : ℕ) (h : a ∈ raw) : s.Recorded π raw k a :=
  s.recorded_single π raw (fun _ => Or.inl h)

lemma recorded_flow (h : s.Formal k x x) : s.Recorded π raw k (π.evaluate s.t x) :=
  s.recorded_single π raw (fun e => Or.inr ⟨x,(h.pair e).left,h.left,rfl⟩)

def record {A : Type} [Monoid A] (P : ℕ → A → A → Prop)
    (one : ∀ k, P k 1 1)
    (weak : ∀ {k r a b}, k ≤ r → P k a b → P r a b)
    (mul : ∀ {k a b c d}, P k a b → P k c d → P (k+1) (a*c) (b*d))
    (f : A →* G) : Cluster A where
  good k S := allPairs P k S ∧ ∀ a ∈ S, s.Recorded π raw k (f a)
  unit k := by
    refine ⟨{1},⟨?_,?_⟩,Set.mem_singleton _⟩
    · intro a ha b hb
      rw [Set.mem_singleton_iff.mp ha,Set.mem_singleton_iff.mp hb]
      exact one k
    · intro a ha
      rw [Set.mem_singleton_iff.mp ha,map_one]
      exact s.recorded_one π raw k
  weaken e h := ⟨fun a ha b hb => weak e (h.1 a ha b hb),
    fun a ha => s.recorded_mono π raw e (h.2 a ha)⟩
  mult {k S T} h u := by
    refine ⟨{z | ∃ a ∈ S, ∃ b ∈ T, a*b=z},⟨?_,?_⟩,fun a ha b hb => ⟨a,ha,b,hb,rfl⟩⟩
    · rintro _ ⟨a,ha,c,hc,rfl⟩ _ ⟨b,hb,d,hd,rfl⟩
      exact mul (h.1 a ha b hb) (u.1 c hc d hd)
    · rintro _ ⟨a,ha,b,hb,rfl⟩
      rw [map_mul]
      exact s.recorded_mul π raw (h.2 a ha) (u.2 b hb)

def actualWords : Cluster G :=
  s.record π raw (s.ActualPair π) (s.actual_one π) (fun e h => s.actual_mono π e h)
    (fun u v => s.actual_mul π u v) (MonoidHom.id G)

def mixedWords : Cluster (F ι H n × G) :=
  s.record π raw (s.Mixed π) (s.mixed_one π) (fun e h => s.mixed_mono π e h)
    (fun u v => s.mixed_mul π u v) (MonoidHom.snd _ _)

end HaefligerThurston.Fourier.Schedule
