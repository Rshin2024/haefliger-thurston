import FiniteDirect.SumTypes
import FiniteDirect.SumLocal

/-!
# A splitting criterion using only replacement data in the base group

The trace hypothesis can be formulated entirely downstairs in advance of
choosing the extension. The permitted automorphisms are any set S, such
as constant conjugations by compactly supported diffeomorphisms.
-/

namespace FiniteOrderTools.Summation
noncomputable section
variable {G E F H : Type} [Group G] [Group E] [Group F] [Group H]

namespace Central

def identity (G : Type) [Group G] : Central G G where
  p := MonoidHom.id G
  onto := Function.surjective_id
  central {x} h y := by
    change x = 1 at h
    rw [h]
    exact Commute.one_left y

structure Covers (C : Central E G) (A : MulAut G) (T : MulAut E) : Prop where
  fixed : C.Fixes T
  proj : ∀ x, C.p (T x) = A (C.p x)

end Central

@[simp] lemma length_onWord (f : E →* G) (l : Word E) : (onWord f l).length = l.length :=
  List.length_map _

lemma entry_onWord (f : E →* G) (l : Word E) (k : ℕ) :
    entry (onWord f l) k = (f (entry l k).1, f (entry l k).2) := by
  unfold onWord entry
  rw [List.getElem?_map]
  cases l[k]? <;> simp

namespace Packing
variable {C : Central E G} {C' : Central H G} {w v : Table F}

/-- Reuse raw replacement data verbatim across extensions. -/
def Move.transfer {B : Packing C F} {B' : Packing C' F} (e : B.D = B'.D)
    (m : B.Move w v) : B'.Move w v where
  Alphabet := m.Alphabet
  s := m.s
  d := m.d
  before := m.before
  after := m.after
  z := m.z
  ready := by intro x; rw [← e]; exact m.ready x
  old := m.old
  new := m.new
  law := m.law
  outsideA := m.outsideA
  outsideB := m.outsideB

def Program.transfer {B : Packing C F} {B' : Packing C' F} (e : B.D = B'.D)
    (p : B.Program w v) : B'.Program w v :=
  ⟨p.count,p.key,p.bound,fun k hk => (p.step k hk).transfer e⟩

variable (B : Packing (Central.identity G) F) {R T : MulAut E}

def lifted (hR : C.Covers B.R R) (hT : C.Covers B.T T) : Packing C F where
  D := B.D
  P := B.P
  mul := B.mul
  cut := B.cut
  get := B.get
  col := B.col
  up := B.up
  down := B.down
  factors := B.factors
  T := T
  R := R
  Tfix := hT.fixed
  Rfix := hR.fixed
  square x := by
    rw [hR.proj,hT.proj,hT.proj,hR.proj]
    exact B.square (C.p x)
  col_spec {x} hx {e} he := by
    rw [hT.proj,he]
    exact B.col_spec hx (e := B.P x) rfl
  up_spec {x} hx {e} he := by
    rw [hR.proj,he]
    exact B.up_spec hx (e := B.P x) rfl

lemma initial_lifted {l : Word E} {J : MulAut G} {K : MulAut E}
    (h : B.Initial w (onWord C.p l) J) (hR : C.Covers B.R R)
    (hT : C.Covers B.T T) (hJ : C.Covers J K) :
    (B.lifted hR hT).Initial w l K := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · simpa only [length_onWord] using h.padA
  · simpa only [length_onWord] using h.padB
  · simpa only [length_onWord] using h.closes
  · intro k hk
    have eq := h.imageA k (by simpa only [length_onWord] using hk)
    rw [entry_onWord] at eq
    rw [hJ.proj]
    exact eq
  · intro k hk
    have eq := h.imageB k (by simpa only [length_onWord] using hk)
    rw [entry_onWord] at eq
    rw [hJ.proj]
    exact eq

end Packing

/-- A witness in the base group. Its definition has no parameter E or C. -/
structure BaseTrace (F : Type) [Group F] (S : Set (MulAut G)) (l : Word G) where
  t : Trace (Central.identity G) F l
  row : t.B.R ∈ S
  col : t.B.T ∈ S
  start : t.J ∈ S

/-- Algebraic form of the summation proposition. The raw packing and
replacement hypotheses make no reference to the proposed extension.
The only additional assumption on the extension is liftability of S. -/
theorem split_of_base_traces (F : Type) [Group F] (S : Set (MulAut G))
    (hp : Perfect G)
    (traces : ∀ l : Word G, val l = 1 → Nonempty (BaseTrace F S l))
    (C : Central E G)
    (lifts : ∀ A ∈ S, ∃ T, C.Covers A T) :
    ∃ s : G →* E, Function.RightInverse s C.p := by
  apply splitting C F hp
  intro l hl
  obtain ⟨b⟩ := traces (onWord C.p l) ((val_map C.p l).trans hl)
  obtain ⟨_,hR⟩ := lifts _ b.row
  obtain ⟨_,hT⟩ := lifts _ b.col
  obtain ⟨K,hJ⟩ := lifts _ b.start
  exact ⟨⟨b.t.B.lifted hR hT,b.t.w,K,
    ⟨b.t.good.a,b.t.good.b,b.t.good.u⟩,b.t.B.initial_lifted b.t.first hR hT hJ,
    b.t.steps.transfer (B := b.t.B) (B' := b.t.B.lifted hR hT) rfl⟩⟩

end
end FiniteOrderTools.Summation
