import AnyCost

/-! A fixed family of predicates for evaluating the five bounded rules. -/
noncomputable section
namespace HaefligerThurston.Dimension

variable {dim : ℕ}

open HaefligerThurston.Summation HaefligerThurston.Hopf.Rewrite
open HaefligerThurston.Rapid HaefligerThurston.Tame HaefligerThurston.RowRate
open HaefligerThurston.Post MeasureTheory Metric
open HaefligerThurston
open scoped ContDiff

variable {μ : Measure (HaefligerThurston.DimSpace dim)} {J : ℕ} (P : Collar.Sobolev.Result μ J)

def Base (b : Budget) (i : ℕ) (x : ℝ) (M : ℕ → ℝ) :=
  b.base μ (depth P) (depth P) i x M

def Tiny (b : Budget) (i : ℕ) (x : ℝ) (M : ℕ → ℝ) :=
  b.tiny μ (depth P) (depth P) 800 i x M

def Error (i : ℕ) (x : ℝ) (A : (HaefligerThurston.DimGroup dim) → Prop) (d : ℕ) (g : (HaefligerThurston.DimGroup dim)) :=
  Inside g.val (Post.outer i) ∧ gauge g (depth P) ≤ x^3000 ∧ Bounded A d g

def Delivered (i : ℕ) (x : ℝ) (err : (HaefligerThurston.DimGroup dim) → Prop) (g : (HaefligerThurston.DimGroup dim)) :=
  g = 1 ∨ ∃ v, err v ∧
    Inside g.val (stageRadius (i+1)).val ∧ gauge g (coreDim dim) ≤ x^90 ∧
    ∀ n, x ≤ P.cut n →
      sob μ (P.s+n) g ≤ costWidth P n i * (1+sob μ (P.s+n) v) / (x^96)^8

def Next (K : ℕ) (A Z : (HaefligerThurston.DimGroup dim) → Prop) (g : (HaefligerThurston.DimGroup dim)) :=
  Z g ∨ ∃ u v, Bounded A K u ∧ Z v ∧ g = u*v*u⁻¹

def Allowed (K : ℕ) (A Z : (HaefligerThurston.DimGroup dim) → Prop) (g : (HaefligerThurston.DimGroup dim)) :=
  Bounded A K g ∨ Next K A Z g

def errWidth (K : ℕ) (b : Budget) := K + b.J + K

variable {P} {i K j : ℕ} {x : ℝ} {M : ℕ → ℝ} {b : Budget} {g h : (HaefligerThurston.DimGroup dim)} {A Z : (HaefligerThurston.DimGroup dim) → Prop}

lemma Base.one (p : 0 < x) (a : ∀ n, 0 ≤ M n) : Base P b i x M 1 := by
  refine ⟨fun _ _ => rfl,by rw [gauge_one];positivity,fun n _ => ?_⟩
  rw [sob_one]
  have e := b.Cone n
  have v := a n
  positivity

lemma Base.core_le (h : Base P b i x M g) : gauge g (coreDim dim) ≤ x^2 :=
  (Rapid.gauge_mono g ((depth_core P).trans (Nat.le_succ _))).trans h.2.1

lemma Base.inside (h : Base P b i x M g) : inBall g :=
  Inside.enlarge h.1 (Post.stage_inside _)

lemma Delivered.low (p : Delivered P i x A g) :
    Inside g.val (stageRadius (i+1)).val ∧ gauge g (coreDim dim) ≤ x^90 := by
  rcases p with rfl|⟨_,_,a,b,_⟩
  · exact ⟨fun _ _ => rfl,by rw [gauge_one];positivity⟩
  · exact ⟨a,b⟩

lemma Delivered.inside (p : Delivered P i x A g) : inBall g :=
  p.low.1.enlarge (stageRadius (i+1)).property.2

lemma Allowed.as_word (p : Allowed K A Z g) :
    Bounded (fun y => A y ∨ Z y) (K+1+K) g := by
  rcases p with h|h|⟨u,v,a,b,rfl⟩
  · exact (widen (D:=fun y => A y ∨ Z y) h (fun _ h => .inl h)).mono (by omega)
  · exact (Bounded.var (A:=fun y => A y ∨ Z y) (.inr h)).mono (by omega)
  · exact conjugate_word (widen a (fun _ h => .inl h)) (Bounded.var (.inr b))

lemma pair_small {a z : ℝ} (ha : 0 ≤ a) (hz : 0 ≤ z) (h : a ≤ z) {w : ℝ}
    (hw : 0 ≤ w) {d : ℝ} (hd : 0 < d) (hu : d ≤ 1) :
    a ≤ z * (1+w) / d^8 := by
  rw [le_div_iff₀ (by positivity)]
  exact ((mul_le_of_le_one_right ha (pow_le_one₀ hd.le hu)).trans h).trans
    (le_mul_of_one_le_right hz (le_add_of_nonneg_right hw))

theorem Room.produce (p : Room P i x) (h : Error P i x A j g) :
    ∃ w : Word (HaefligerThurston.DimGroup dim), w.length ≤ J ∧ val w = g ∧
      RowIn (Delivered P i x (Error P i x A j)) w := by
  have hx := p.pos
  have hd := pow_pos hx 96
  have hd' := p.star.trans P.positive.2.2.1
  have he : gauge g (P.s+3) ≤ P.c * (x^96)^17 :=
    ((Rapid.gauge_mono g (by unfold depth;omega)).trans h.2.1).trans p.input
  obtain ⟨w,hw,v,f⟩ := P.factor (collarRadius i) (stageWidth i) g h.1 _ hd p.star he
  refine ⟨w,hw,v,fun y hy => ?_⟩
  obtain ⟨a,b,e⟩ := f y hy
  obtain ⟨l,k,_⟩ := e (coreDim dim) p.low
  have hl := (pay p.pos p.cap p.cost (by decide : 90 < 96))
  have hr := Room.second P p ((Rapid.gauge_mono g (depth_ge _)).trans h.2.1)
  have d (n : ℕ) (u : x ≤ P.cut n) : x^96 ≤ P.cut n :=
    (by simpa using pow_le_pow_of_le_one hx.le p.cap (by decide : 1 ≤ 96) : x^96 ≤ x).trans u
  refine ⟨.inr ⟨g,h,a.enlarge (collar_room _),l.trans hl,?_⟩,
    .inr ⟨g,h,b.enlarge (collar_room _),k.trans hr,?_⟩⟩
  · intro n u
    apply pair_small (sob_nn ..) (costWidth_pos _ _ _).le _ (sob_nn ..) hd hd'
    exact (e n (d n u)).2.2.1
  · exact fun n u => (e n (d n u)).2.2.2

end HaefligerThurston.Dimension
