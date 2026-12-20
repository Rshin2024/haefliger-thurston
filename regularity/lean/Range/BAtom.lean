import Range.BRefine
import Range.BPartition
import Range.TJoin
import Range.TCell
import Mathlib.Data.Set.Finite.Powerset

/-! Realized Boolean atoms and the finite family of all forward test images. -/
noncomputable section
namespace HTRange
open FiniteTransport
variable {n p B : ℕ}

structure Atoms (U : Set (E n)) (X : Set (Set (E n))) where
  ι : Type
  fin : Fintype ι
  P : Partition U ι
  realized : P.Realized
  split : ∀ S ∈ X, Split U S
  classify : ∀ i x y, x ∈ P.part i → y ∈ U →
    (y ∈ P.part i ↔ ∀ S ∈ X, (x ∈ S ↔ y ∈ S))

attribute [instance] Atoms.fin

/-- Target partitions refine all incoming images. -/
structure AtomSystem (K : Shape p B → Set (E n))
    (W : Shape p B → Set (Set (E n)))
    (f : ∀ {s t : Shape p B}, Arrow s t → E n → E n) where
  ι : Shape p B → Type
  fin : ∀ s, Fintype (ι s)
  P : ∀ s, Partition (K s) (ι s)
  realized : ∀ s, (P s).Realized
  region : ∀ s S, S ∈ W s → ∃ a, (P s).region a = S
  refines : ∀ {s t} (u : Arrow s t), Refines (P s) (P t) (f u)

attribute [instance] AtomSystem.fin

namespace Atoms
variable {U V : Set (E n)} {X Y : Set (Set (E n))}

private def pattern (X : Set (Set (E n))) (x : E n) : Set (Set (E n)) :=
  {S | S ∈ X ∧ x ∈ S}

private theorem pattern_iff (x y : E n) :
    pattern X x = pattern X y ↔ ∀ S ∈ X, (x ∈ S ↔ y ∈ S) := by
  constructor
  · intro he S hS
    have e : S ∈ pattern X x ↔ S ∈ pattern X y := by rw [he]
    simpa only [pattern, Set.mem_ofPred_eq, hS, true_and] using e
  · intro he
    ext S
    exact and_congr_right (he S)

private theorem pattern_split (hfin : X.Finite) (hs : ∀ S ∈ X, Split U S)
    (i : Set (Set (E n))) (hi : i ∈ pattern X '' U) :
    Split U {x | x ∈ U ∧ pattern X x = i} := by
  obtain ⟨a, _, rfl⟩ := hi
  refine ⟨fun _ hx => hx.1, ?_⟩
  have eq : (Subtype.val ⁻¹' {x | x ∈ U ∧ pattern X x = pattern X a} : Set U) =
      ⋂ S ∈ X, {x : U | ((x : E n) ∈ S ↔ a ∈ S)} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, x.property, true_and, pattern_iff,
      Set.mem_iInter]
  rw [eq]
  refine hfin.isClopen_biInter fun S hS => ?_
  by_cases ha : a ∈ S
  · simp only [ha, iff_true]
    exact (hs S hS).clopen
  · simp only [ha, iff_false]
    exact (hs S hS).clopen.compl

def ofFinite (hfin : X.Finite) (hs : ∀ S ∈ X, Split U S) : Atoms U X where
  ι := ↥(pattern X '' U)
  fin := (hfin.powerset.subset (show pattern X '' U ⊆ 𝒫 X from by
    rintro _ ⟨x, _, rfl⟩ _ h
    exact h.1)).fintype
  P := {
    part := fun i => {x | x ∈ U ∧ pattern X x = i.val}
    split := fun i => pattern_split hfin hs i.val i.property
    pair := by
      intro i j ne
      exact Set.disjoint_left.mpr fun _ hi hj => ne (Subtype.ext (hi.2.symm.trans hj.2))
    cover := fun x hx => ⟨⟨pattern X x, x, hx, rfl⟩, hx, rfl⟩
  }
  realized := by
    intro i
    obtain ⟨x, hx, he⟩ := i.property
    exact ⟨x, hx, he⟩
  split := hs
  classify := by
    intro i x y hx hy
    change (y ∈ U ∧ pattern X y = i.val) ↔ _
    rw [← hx.2, and_iff_right hy, eq_comm, pattern_iff]

variable (p : Atoms U X)

theorem same (i : p.ι) (x y : E n) (hx : x ∈ p.P.part i) (hy : y ∈ p.P.part i) :
    ∀ S ∈ X, (x ∈ S ↔ y ∈ S) :=
  (p.classify i x y hx ((p.P.split i).sub hy)).mp hy

def mask (S : Set (E n)) : Set p.ι := {i | (p.P.part i ∩ S).Nonempty}

theorem region_mask (S : Set (E n)) (hS : S ∈ X) : p.P.region (p.mask S) = S := by
  ext x
  simp only [Partition.region, Set.mem_iUnion]
  constructor
  · rintro ⟨i, ⟨y, hy, hys⟩, hx⟩
    exact (p.same i y x hy hx S hS).mp hys
  · intro hx
    obtain ⟨i, hi⟩ := p.P.cover x ((p.split S hS).sub hx)
    exact ⟨i, ⟨x, hi, hx⟩, hi⟩

theorem region (S : Set (E n)) (hS : S ∈ X) : ∃ s, p.P.region s = S :=
  ⟨p.mask S, p.region_mask S hS⟩

theorem refines (q : Atoms V Y) {f : E n → E n} (hf : Set.InjOn f U)
    (hall : f '' U ∈ Y) (hmap : ∀ S ∈ X, f '' S ∈ Y) : Refines p.P q.P f := by
  refine ⟨fun x hx => (q.split _ hall).sub ⟨x,hx,rfl⟩, hf, ?_⟩
  rintro i j ⟨_, hj, x, hi, rfl⟩ y hy
  have hx := (p.P.split i).sub hi
  have hxy := q.same j _ _ hj hy
  obtain ⟨z, hz, rfl⟩ := (hxy _ hall).mp ⟨x, hx, rfl⟩
  refine ⟨z, (p.classify i x z hi hz).mpr ?_, rfl⟩
  intro S hS
  have pull (u : E n) (hu : u ∈ U) : (f u ∈ f '' S ↔ u ∈ S) := by
    constructor
    · rintro ⟨v, hv, he⟩
      exact (hf ((p.split S hS).sub hv) hu he) ▸ hv
    · exact fun h => ⟨u, h, rfl⟩
  exact (pull x hx).symm.trans ((hxy _ (hmap S hS)).trans (pull z hz))

end Atoms

namespace Split
variable {U V S : Set (E n)} {f : E n → E n}

private theorem atomic_compact (h : Split U S) (hU : IsCompact U) : IsCompact S := by
  obtain ⟨W, hW, e⟩ := isClosed_induced_iff.mp h.clopen.isClosed
  have eq : U ∩ W = S := by
    ext x
    have hw (hx : x ∈ U) : x ∈ W ↔ x ∈ S := Set.ext_iff.mp e ⟨x,hx⟩
    exact ⟨fun hx => (hw hx.1).mp hx.2, fun hx => ⟨h.sub hx, (hw (h.sub hx)).mpr hx⟩⟩
  rw [← eq]
  exact hU.inter_right hW

/-- Continuous embeddings of compact carriers with clopen image preserve clopens. -/
theorem image_of_compact (h : Split U S) (hU : IsCompact U)
    (hc : ContinuousOn f U) (hi : Set.InjOn f U) (hf : Split V (f '' U)) :
    Split V (f '' S) := by
  have hS := ((h.atomic_compact hU).image_of_continuousOn (hc.mono h.sub)).isClosed
  have hSc := ((h.compl.atomic_compact hU).image_of_continuousOn
    (hc.mono h.compl.sub)).isClosed
  refine ⟨(Set.image_mono h.sub).trans hf.sub, hS.preimage continuous_subtype_val, ?_⟩
  have eq : f '' S = f '' U \ f '' (U \ S) := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      refine ⟨⟨x, h.sub hx, rfl⟩, ?_⟩
      rintro ⟨z, ⟨hz, hn⟩, he⟩
      exact hn ((hi hz (h.sub hx) he).symm ▸ hx)
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, Classical.byContradiction (fun he => hn ⟨x,⟨hx,he⟩,rfl⟩), rfl⟩
  rw [eq, Set.preimage_sdiff]
  exact hf.clopen.isOpen.sdiff (hSc.preimage continuous_subtype_val)

end Split

namespace AtomSystem

variable (W : Shape p B → Set (Set (E n)))
    (f : ∀ {s t : Shape p B}, Arrow s t → E n → E n)

/-- All forward images, including identity and composite arrows. -/
def forward (t : Shape p B) : Set (Set (E n)) :=
  ⋃ s, ⋃ u : Arrow s t, Set.image (f u) '' W s

theorem mem_forward (t : Shape p B) (S : Set (E n)) :
    S ∈ forward W f t ↔ ∃ (s : Shape p B) (u : Arrow s t) (R : Set (E n)),
      R ∈ W s ∧ f u '' R = S := by
  simp only [forward, Set.mem_iUnion, Set.mem_image]

theorem forward_finite (hfin : ∀ s, (W s).Finite) (t : Shape p B) :
    (forward W f t).Finite :=
  Set.finite_iUnion fun s => Set.finite_iUnion fun _ => (hfin s).image _

end AtomSystem

namespace AtomSystem

variable (K : Shape p B → Set (E n)) (W : Shape p B → Set (Set (E n)))
    (f : ∀ {s t : Shape p B}, Arrow s t → E n → E n)

/-- Boolean atoms of all incoming test images provide a single compatible
system. No inverse-image closure or iterative refinement is needed. -/
def ofFinite
    (hfin : ∀ s, (W s).Finite)
    (hs : ∀ s S, S ∈ W s → Split (K s) S)
    (hfull : ∀ s, K s ∈ W s)
    (hc : ∀ s, IsCompact (K s))
    (hcont : ∀ {s t} (u : Arrow s t), ContinuousOn (f u) (K s))
    (hinj : ∀ {s t} (u : Arrow s t), Set.InjOn (f u) (K s))
    (him : ∀ {s t} (u : Arrow s t), Split (K t) (f u '' K s))
    (hid : ∀ s, Set.EqOn (f (Arrow.id s)) id (K s))
    (hcomp : ∀ {s t v} (u : Arrow s t) (a : Arrow t v),
      Set.EqOn (f (u.trans a)) (f a ∘ f u) (K s)) : AtomSystem K W f := by
  have hsplit (t : Shape p B) (S : Set (E n)) (he : S ∈ forward W f t) :
      Split (K t) S := by
    obtain ⟨s,u,R,hR,rfl⟩ := (mem_forward W f t S).mp he
    exact (hs s R hR).image_of_compact (hc s) (hcont u) (hinj u) (him u)
  let A (s : Shape p B) := Atoms.ofFinite (forward_finite W f hfin s) (hsplit s)
  refine ⟨fun s => (A s).ι, fun s => (A s).fin, fun s => (A s).P,
    fun s => (A s).realized, ?_, ?_⟩
  · intro s S hS
    apply (A s).region S
    exact (mem_forward W f s S).mpr
      ⟨s, Arrow.id s, S, hS, ((hid s).mono (hs s S hS).sub).image_eq_self⟩
  intro s t u
  apply (A s).refines (A t) (hinj u)
  · exact (mem_forward W f t _).mpr ⟨s,u,K s,hfull s,rfl⟩
  intro S hS
  obtain ⟨v,a,R,hR,rfl⟩ := (mem_forward W f s S).mp hS
  refine (mem_forward W f t _).mpr ⟨v,a.trans u,R,hR,?_⟩
  rw [Set.image_image]
  exact ((hcomp a u).mono (hs v R hR).sub).image_eq

end AtomSystem
end HTRange
