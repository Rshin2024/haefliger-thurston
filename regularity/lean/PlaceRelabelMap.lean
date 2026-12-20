import PlaceRelabelWeight

/-!
# Identity extension on simultaneous and projected complexes
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Relabel
open Rapid ThinArray AffinePlot Set Filter Real Refinement

variable {I J E D P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {b : Weight J} {n : ℕ} (f : Relabel a b)

def simplex (x : Simplex a D P n) : Simplex b D P n :=
  ⟨f.put x.val (fun _ => Plot.constant),let ⟨_,h⟩ := x.property;⟨_,f.extendPlot h⟩⟩

lemma simplex_hit (x : Simplex a D P n) (i : I) :
    (f.simplex x).val (f.slot i) = x.val i := f.hit x.val (fun _ => Plot.constant) i

lemma simplex_miss (x : Simplex a D P n) {j : J} (hj : j ∉ range f.slot) :
    (f.simplex x).val j = Plot.constant := f.miss x.val (fun _ => Plot.constant) hj

lemma simplex_fits {r : I → ℝ} {s : J → ℝ} (hs : ∀ j, 0 < s j)
    (he : ∀ i, r i ≤ s (f.slot i)) {x : Simplex a ℝ E n} (h : Fits r x) :
    Fits s (f.simplex x) := by
  intro j
  by_cases he' : j ∈ range f.slot
  · obtain ⟨i,rfl⟩ := he'
    obtain ⟨c,hc,hr,hf⟩ := h i
    exact ⟨c,hc,hr.trans_le (he i),by rw [simplex_hit];exact hf⟩
  obtain ⟨c,hc,hr,hf⟩ := Fits.base (a:=b) (n:=n) (E:=E) hs j
  exact ⟨c,hc,hr,by rw [simplex_miss _ _ he'];exact hf⟩

def zeroExtend {X : Type} [AddCommGroup X] : (I → X) →+ (J → X) where
  toFun x := f.put x 0
  map_zero' := by
    funext j
    by_cases e : j ∈ range f.slot
    · obtain ⟨i,rfl⟩ := e
      rw [hit]
      rfl
    rw [miss _ _ _ e]
  map_add' x y := by
    funext j
    rw [Pi.add_apply]
    by_cases e : j ∈ range f.slot
    · obtain ⟨i,rfl⟩ := e
      rw [hit,hit,hit,Pi.add_apply]
    rw [miss _ _ _ e,miss _ _ _ e,miss _ _ _ e,Pi.zero_apply,zero_add]

lemma zero_hit {X : Type} [AddCommGroup X] (x : I → X) (i : I) :
    f.zeroExtend x (f.slot i) = x i := f.hit _ _ _

lemma zero_miss {X : Type} [AddCommGroup X] (x : I → X) {j : J} (hj : j ∉ range f.slot) :
    f.zeroExtend x j = 0 := f.miss _ _ hj

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

def simultaneous (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] : Model.Map (family a D P) (family b D P) where
  f := f.simplex
  based n := by
    apply Simplex.ext
    intro j
    by_cases e : j ∈ range f.slot
    · obtain ⟨i,rfl⟩ := e
      exact f.simplex_hit _ _
    exact f.simplex_miss _ e
  pull x v := by
    apply Simplex.ext
    intro j
    change (f.simplex (Simplex.pull x (corner ∘ v))).val j =
      ((f.simplex x).val j).pull (corner ∘ v)
    by_cases e : j ∈ range f.slot
    · obtain ⟨i,rfl⟩ := e
      rw [simplex_hit,simplex_hit]
      rfl
    rw [simplex_miss _ _ e,simplex_miss _ _ e,pull_constant]

lemma read_formula {z : (family a D P).A} (hz : z ∈ (family a D P).grade n) :
    (slots b D P).eval ((f.simultaneous D P).linear z) =
      f.zeroExtend ((slots a D P).eval z) := by
  apply eq_of_span (f:=(slots b D P).eval.comp (f.simultaneous D P).linear)
    (g:=f.zeroExtend.comp (slots a D P).eval) _ hz
  rintro _ ⟨x,rfl⟩
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Model.Map.linear_red]
  funext j
  change (evaluate b D P j).linear (Model.red (M:=family b D P) (f.simplex x)) =
    f.zeroExtend (readSlots (Model.red (M:=family a D P) x)) j
  rw [Model.Map.linear_red]
  by_cases e : j ∈ range f.slot
  · obtain ⟨i,rfl⟩ := e
    rw [zero_hit]
    change Model.red _ = (evaluate a D P i).linear (Model.red x)
    rw [Model.Map.linear_red]
    exact congrArg (Model.red (M:=ordinary (D × P))) (f.simplex_hit _ _)
  rw [zero_miss _ _ e]
  exact (congrArg (Model.red (M:=ordinary (D × P))) (f.simplex_miss x e)).trans (Model.red_base _ _)

def projected (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [FiniteDimensional ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Assembly.ChainMap (slots a D P).Q (slots b D P).Q where
  f := f.zeroExtend
  grade := by
    rintro n _ ⟨z,hz,rfl⟩
    exact ⟨_,(f.simultaneous D P).grade hz,f.read_formula hz⟩
  commute _ z _ := by
    funext j
    change (ordinary (D × P)).d (f.zeroExtend z j) = f.zeroExtend _ j
    by_cases e : j ∈ range f.slot
    · obtain ⟨i,rfl⟩ := e
      rw [zero_hit,zero_hit]
      rfl
    rw [zero_miss _ _ e,zero_miss _ _ e,map_zero]

end HaefligerThurston.Placement.Linear.Relabel
