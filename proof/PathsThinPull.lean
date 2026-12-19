import PathsThinIndex

/-! Exact restriction of simultaneous families along weight-preserving
injections. This gives a chain retraction of the extension by identities. -/

noncomputable section
namespace HaefligerThurston.Paths.Array
open ThinArray AffinePlot Filter Set
open Placement.Linear Placement.Linear.Model
open scoped Classical

variable {I J D P : Type} {a : Weight I} {b : Weight J} {n p : ℕ}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

variable (f : Relabel a b) (e : ∀ i, b.val (f.slot i)=a.val i)

def pullWitness (w : Witness b) : Witness a where
  val i := w.val (f.slot i)
  nonneg _ := w.nonneg _
  faster M h := by
    filter_upwards [f.slot.injective.tendsto_cofinite.eventually (w.faster M h)] with i hi
    rw [←e];exact hi

omit [FiniteDimensional ℝ D] [FiniteDimensional ℝ P] in
lemma pullOver {w : Witness b} {x : J → Plot (D × P) n} (h : PlotOver w x) :
    PlotOver (pullWitness f e w) (x ∘ f.slot) := by
  obtain ⟨u,hu,he⟩ := h.smooth
  obtain ⟨R,hr,hR⟩ := h.supports
  refine ⟨⟨u ∘ f.slot,⟨fun _ => hu.smooth _,?_⟩,
    f.slot.injective.tendsto_cofinite.eventually he⟩,R,hr,fun _ => hR _⟩
  intro k
  obtain ⟨c,hc,hf⟩ := hu.norm k
  exact ⟨_,hc.copy f.slot,fun _ => hf _⟩

def pullback (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Model.Map (family b D P) (family a D P) where
  f x := ⟨x.val ∘ f.slot,by
    obtain ⟨w,h⟩ := x.property
    exact ⟨_,pullOver f e h⟩⟩
  based _ := rfl
  pull _ _ := rfl

lemma pullback_at (x : Simplex b D P n) (i : I) :
    ((pullback f e D P).f x).val i=x.val (f.slot i) := rfl

lemma pullback_slots (x : (family b D P).A) (i : I) :
    (slots a D P).eval ((pullback f e D P).linear x) i=
      (slots b D P).eval x (f.slot i) := by
  apply on_gen (f:=(evaluate a D P i).linear.comp (pullback f e D P).linear)
    (g:=(evaluate b D P (f.slot i)).linear)
  intro n z
  simp only [AddMonoidHom.comp_apply,Model.Map.linear_gen]
  rfl

lemma retract (x : (family a D P).A) :
    (pullback f e D P).linear ((f.simultaneous D P).linear x)=x := by
  apply on_gen (f:=(pullback f e D P).linear.comp (f.simultaneous D P).linear)
    (g:=AddMonoidHom.id _)
  intro n z
  rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.Map.linear_gen,AddMonoidHom.id_apply]
  exact congrArg Model.gen (Simplex.ext (fun i => f.simplex_hit z i))

lemma image (x : (family b D P).A) :
    (f.simultaneous D P).linear ((pullback f e D P).linear x) =
      (Placement.Linear.mask b D P (range f.slot)).linear x := by
  apply on_gen (f:=(f.simultaneous D P).linear.comp (pullback f e D P).linear)
  intro n z
  rw [AddMonoidHom.comp_apply,Model.Map.linear_gen,Model.Map.linear_gen,Model.Map.linear_gen]
  apply congrArg Model.gen
  apply Simplex.ext
  intro j
  change (f.simplex _).val j=(Simplex.mask _ z).val j
  by_cases h : j∈range f.slot
  · rw [Simplex.mask_mem h]
    obtain ⟨i,rfl⟩ := h
    exact f.simplex_hit _ i
  rw [Simplex.mask_out h,f.simplex_miss _ h]

lemma retract_class (x : (family a D P).complex.H n) :
    (pullback f e D P).chain.map n ((f.simultaneous D P).chain.map n x)=x := by
  obtain ⟨z,rfl⟩ := (family a D P).complex.cls_surj n x
  simp only [Assembly.ChainMap.map_cls]
  exact congrArg ((family a D P).complex.cls n) (Subtype.ext (retract f e z.val))

def restrict (a : Weight ℕ) (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] (N : ℕ) :
    Model.Map (family a D P) (family (tail a N) D P) :=
  pullback (includeTail a N) (fun _ => rfl) D P

lemma restrict_at (a : Weight ℕ) (N : ℕ) (x : Simplex a D P n) (i : ℕ) :
    ((restrict a D P N).f x).val i=x.val (i+N) := rfl

lemma restrict_slot (a : Weight ℕ) (N : ℕ) (x : (family a D P).A) (i : ℕ) :
    (slots (tail a N) D P).eval ((restrict a D P N).linear x) i =
      (slots a D P).eval x (i+N) :=
  pullback_slots (includeTail a N) (fun _ => rfl) x i

end HaefligerThurston.Paths.Array
