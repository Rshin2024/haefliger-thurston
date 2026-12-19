import FiniteSlotCoreComparison

/-!
# Full arrays represented over their cofinite germs
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Filter Set
open AffinePlot (Point corner bary)

variable {M : Model}

structure Full (I E B J : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Action M) where
  room : I → Rooms B E
  seam : I → E → E → Prop
  sheet : J → I → Set E
  apart : ∀ i x y, seam i x y → x ∉ (room i).total ∧ y ∉ (room i).total
  inside : ∀ j i, (room i).total ⊆ sheet j i
  tail : Equations A J
  represents : ∀ {n}, M.obj n → (I → Plot E n) → Prop
  base : ∀ n, represents (M.base n) (fun _ => Plot.base)
  exists_rep : ∀ {n} (x : M.obj n), ∃ f, represents x f ∧ ∀ i, (periodic (seam i)).fits (f i)
  congr : ∀ {n} {x : M.obj n} {f g}, represents x f → f =ᶠ[cofinite] g → represents x g
  sample : ∀ {n m} {x : M.obj n} {f}, represents x f → ∀ v : Fin (m+1) → Point n,
    represents (A.sample x v) (fun i => (f i).pull v)
  equal : ∀ {n} {x y : M.obj n} {f g}, represents x f → represents y g →
    (x = y ↔ f =ᶠ[cofinite] g)
  compact : ∀ {n} {x y : M.obj n} {f g}, represents x f → represents y g →
    tail.compact.same x y → ∀ᶠ i in cofinite, Marked (room i).total (f i) (g i)
  selected : ∀ j, ∀ {n} {x y : M.obj n} {f g}, represents x f → represents y g →
    (tail.sheet j).same x y → ∀ᶠ i in cofinite, Look (sheet j i) (f i) (g i)

namespace Full

variable {A : Action M} {I E B J : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  (D : Full I E B J A) {n m k : ℕ}

structure Entry (n : ℕ) where
  germ : M.obj n
  slot : I → Plot E n
  rep : D.represents germ slot
  allowed : ∀ i, (periodic (D.seam i)).fits (slot i)

namespace Entry

@[ext] lemma ext {D : Full I E B J A} {x y : D.Entry n} (h : ∀ i, x.slot i = y.slot i) :
    x = y := by
  have hg := (D.equal x.rep y.rep).mpr (Eventually.of_forall h)
  cases x
  cases y
  congr
  exact funext h

def base (n : ℕ) : D.Entry n :=
  ⟨_,_,D.base _,fun i => (periodic (D.seam i)).base n⟩

def pull {D : Full I E B J A} (x : D.Entry n) (v : Fin (m+1) → Point n) : D.Entry m :=
  ⟨_,_,D.sample x.rep v,fun i => (periodic (D.seam i)).sample (x.allowed i) v⟩

lemma vertex (x : D.Entry 0) : x = base D 0 := ext (fun i => Plot.vertex (x.slot i))

lemma pull_id (x : D.Entry n) : x.pull corner = x := ext (fun i => (x.slot i).pull_id)

lemma pull_base (v : Fin (m+1) → Point n) : (base D n).pull v = base D m :=
  ext (fun _ => Plot.pull_base _)

lemma pull_comp (x : D.Entry n) (v : Fin (m+1) → Point n) (u : Fin (k+1) → Point m) :
    (x.pull v).pull u = x.pull (fun i => bary v (u i)) :=
  ext (fun i => (x.slot i).pull_comp v u)

end Entry

abbrev model : Model where
  obj := D.Entry
  base := Entry.base D
  vertex := Entry.vertex D
  pull x f := x.pull (corner ∘ f)
  identity := Entry.pull_id D
  base_pull _ := Entry.pull_base D _
  comp x f g := by
    rw [Entry.pull_comp]
    simp only [Function.comp_def,AffinePlot.bary_corner]

def action : Action D.model where
  sample x v := x.pull v
  based := Entry.pull_base D
  corner _ _ := rfl
  compose := Entry.pull_comp D

def project : Map D.model M where
  f x := x.germ
  based _ := rfl
  pull x f := A.corner x.germ f

def atSlot (i : I) : Map D.model (FiniteSlot.model E) where
  f x := x.slot i
  based _ := rfl
  pull _ _ := rfl

def tests : Equations D.action J where
  compact := {
    same x y := D.tail.compact.same x.germ y.germ ∧
      ∀ i, Marked (D.room i).total (x.slot i) (y.slot i)
    equiv _ := ⟨fun _ => ⟨(D.tail.compact.equiv _).refl _,fun _ => (Marked.equiv _).refl _⟩,
      fun e => ⟨(D.tail.compact.equiv _).symm e.1,fun i => (Marked.equiv _).symm (e.2 i)⟩,
      fun e h => ⟨(D.tail.compact.equiv _).trans e.1 h.1,
        fun i => (Marked.equiv _).trans (e.2 i) (h.2 i)⟩⟩
    sample := by
      rintro n m x y ⟨e,h⟩ v
      refine ⟨D.tail.compact.sample e v,?_⟩
      intro i
      obtain ⟨K,hk,k,p⟩ := h i
      exact ⟨K,hk,k,p.pull v⟩ }
  sheet j := {
    same x y := (D.tail.sheet j).same x.germ y.germ ∧
      ∀ i, Look (D.sheet j i) (x.slot i) (y.slot i)
    equiv _ := ⟨fun _ => ⟨((D.tail.sheet j).equiv _).refl _,fun _ => (Look.equiv _).refl _⟩,
      fun e => ⟨((D.tail.sheet j).equiv _).symm e.1,fun i => (Look.equiv _).symm (e.2 i)⟩,
      fun e h => ⟨((D.tail.sheet j).equiv _).trans e.1 h.1,
        fun i => (Look.equiv _).trans (e.2 i) (h.2 i)⟩⟩
    sample e v := ⟨(D.tail.sheet j).sample e.1 v,fun i => (e.2 i).pull v⟩ }

end Full
end HaefligerThurston.FiniteSlot
