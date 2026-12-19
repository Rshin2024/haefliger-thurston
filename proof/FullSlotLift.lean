import FullSlotKernel

/-!
# Realizing all the equalities of a finite tail chain at every slot

The choices of representatives are made once per label. Clearing a
common finite set of coordinates restores every relevant equality.
No compatibility of these choices with face maps is required.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Full
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup

variable {M : Model} {A : Action M} {I E B J W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (D : Full I E B J A) {n : ℕ}

def rep (x : M.obj n) : D.Entry n where
  germ := x
  slot := (D.exists_rep x).choose
  rep := (D.exists_rep x).choose_spec.1
  allowed := (D.exists_rep x).choose_spec.2

def restore (s : Finset I) : M.A →+ D.model.A :=
  Model.extend (fun _ x => gen (M:=D.model) (D.masked s (D.rep x)))

lemma restore_gen (s : Finset I) (x : M.obj n) :
    D.restore s (gen x) = gen (M:=D.model) (D.masked s (D.rep x)) := extend_gen _ _

lemma restore_eq (s : Finset I) (z : M.A) : D.project.linear (D.restore s z) = z := by
  apply on_gen (f:=D.project.linear.comp (D.restore s)) (g:=AddMonoidHom.id _)
  intro n x
  rw [AddMonoidHom.comp_apply,D.restore_gen,Map.linear_gen,AddMonoidHom.id_apply]
  rfl

def Matches (T : Set (M.obj n)) (s : Finset I) :=
  ∀ x ∈ T, ∀ y ∈ T,
    (D.tail.compact.same x y → D.tests.compact.same (D.masked s (D.rep x)) (D.masked s (D.rep y))) ∧
    ∀ j, (D.tail.sheet j).same x y → (D.tests.sheet j).same
      (D.masked s (D.rep x)) (D.masked s (D.rep y))

lemma eventually_pairs [Finite J] (x y : M.obj n) :
    ∀ᶠ i in cofinite,
      (D.tail.compact.same x y → Marked (D.room i).total ((D.rep x).slot i) ((D.rep y).slot i)) ∧
      ∀ j, (D.tail.sheet j).same x y →
        Look (D.sheet j i) ((D.rep x).slot i) ((D.rep y).slot i) := by
  apply Eventually.and
  · by_cases e : D.tail.compact.same x y
    · exact (D.compact (D.rep x).rep (D.rep y).rep e).mono (fun _ h _ => h)
    exact Eventually.of_forall (fun _ h => (e h).elim)
  apply eventually_all.mpr
  intro j
  by_cases e : (D.tail.sheet j).same x y
  · exact (D.selected j (D.rep x).rep (D.rep y).rep e).mono (fun _ h _ => h)
  exact Eventually.of_forall (fun _ h => (e h).elim)

lemma matching [Finite J] {T : Set (M.obj n)} (h : T.Finite) : ∃ s, D.Matches T s := by
  obtain ⟨s,hs⟩ := outside_finset ((eventually_all_finite h).mpr (fun x _ =>
    (eventually_all_finite h).mpr (fun y _ => D.eventually_pairs x y)))
  refine ⟨s,?_⟩
  intro x hx y hy
  constructor
  · intro e
    refine ⟨e,?_⟩
    intro i
    by_cases hi : i ∈ s
    · rw [D.mask_in _ _ hi,D.mask_in _ _ hi]
      exact (Marked.equiv _).refl _
    rw [D.mask_out _ _ hi,D.mask_out _ _ hi]
    exact (hs i hi x hx y hy).1 e
  intro j e
  refine ⟨e,?_⟩
  intro i
  by_cases hi : i ∈ s
  · rw [D.mask_in _ _ hi,D.mask_in _ _ hi]
    exact (Look.equiv _).refl _
  rw [D.mask_out _ _ hi,D.mask_out _ _ hi]
  exact (hs i hi x hx y hy).2 j e

lemma restore_kernel {T : Set (M.obj n)} {s : Finset I}
    {P : Test A} {Q : Test D.action} {z : M.A} (hz : z ∈ span M n (· ∈ T))
    (h : z ∈ P.ker n) (e : ∀ x ∈ T, ∀ y ∈ T, P.same x y →
      Q.same (D.masked s (D.rep x)) (D.masked s (D.rep y))) :
    D.restore s z ∈ Q.ker n := by
  have k := restrict_pairs (P.equiv n) hz h
  apply map_of_span _ k
  rintro _ ⟨x,y,⟨hx,hy,hxy⟩,rfl⟩
  rw [map_sub,D.restore_gen,D.restore_gen]
  exact pair_gen (M:=D.model) (R:=Q.same) (e _ hx _ hy hxy)

theorem lift [Finite J] [Finite W] {H : J → AddSubgroup (FreeAbelianGroup W)}
    {z : Col W M} (hz : z ∈ D.tail.fit H n) :
    ∃ v ∈ D.tests.fit H n, D.project.linear.comp v = z := by
  obtain ⟨a,b⟩ := (D.tail.mem H).mp hz
  obtain ⟨T,hT,ht⟩ := finite_columns (M:=M) (z:=z) (fun w => D.tail.compact.ker_block (a w))
  obtain ⟨s,hs⟩ := D.matching hT
  refine ⟨(D.restore s).comp z,(D.tests.mem H).mpr ⟨?_,?_⟩,AddMonoidHom.ext
    (fun w => D.restore_eq _ (z w))⟩
  · exact fun w => D.restore_kernel (ht w) (a w) (fun x hx y hy => (hs x hx y hy).1)
  exact fun j w hw => D.restore_kernel (ht w) (b j w hw) (fun x hx y hy => (hs x hx y hy).2 j)

end HaefligerThurston.FiniteSlot.Full
