import FiniteDirect.Order
import FiniteDirect.FrameMixDerivative
import FiniteDirect.GermStringsLink

/-!
# Anchored systems of transverse charts

The supports of the original weights are enlarged, still inside the open
domains of the charts. The enlarged closed sets record which coefficients
can occur after approximation. An anchored system uses fixed local
diffeomorphisms from one chosen coordinate to all locally relevant ones.
-/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Hur Filter Set

variable {n m : ℕ} {X : Type} [TopologicalSpace X]
namespace Front

variable {d : FramedCover n m X}

structure Buffer (d : FramedCover n m X) where
  L : IX m → Set X
  closed : ∀ i, IsClosed (L i)
  inside : ∀ i, L i ⊆ d.U i
  room : ∀ i, closure {x | (d.w x).val i ≠ 0} ⊆ interior (L i)

namespace Buffer

lemma exists_buffer (d : FramedCover n m X) [NormalSpace X] : Nonempty (Buffer d) := by
  choose V ho hw hV using fun i =>
    normal_exists_closure_subset isClosed_closure (d.isOpen i) (d.support i)
  exact ⟨fun i => closure (V i),fun _ => isClosed_closure,hV,fun i =>
    (hw i).trans (interior_maximal subset_closure (ho i))⟩

variable (b : Buffer d)

lemma has (x : X) (i : IX m) (h : (d.w x).val i ≠ 0) : x ∈ b.L i :=
  interior_subset (b.room i (subset_closure h))

lemma exists_label (x : X) : ∃ i, x ∈ b.L i := by
  obtain ⟨i,h⟩ := d.exists_active x
  exact ⟨i,b.has x i h⟩

lemma near (x : X) : ∀ᶠ y in 𝓝 x, ∀ i, y ∈ b.L i → x ∈ b.L i := by
  apply eventually_all.mpr
  intro i
  by_cases h : x ∈ b.L i
  · exact Eventually.of_forall fun _ _ => h
  · filter_upwards [(b.closed i).isOpen_compl.mem_nhds h] with y hy
    exact fun he => (hy he).elim

def Permitted (x : X) (C : Param n m) : Prop :=
  ∀ a, x ∉ b.L a → C.1 a = 0

lemma permitted_center (x : X) : b.Permitted x (central d x) :=
  fun a hx => coeff_zero d x a (Classical.byContradiction fun hw => hx (b.has x a hw))

lemma tighter {x y : X} (h : ∀ i, y ∈ b.L i → x ∈ b.L i) {C : Param n m}
    (k : b.Permitted y C) : b.Permitted x C :=
  fun i hi => k i (fun t => hi (h i t))

end Buffer

structure Patch (n m : ℕ) where
  anchor : IX m
  labels : Set (IX m)
  g : Family n m
  F : Chart (Param n m)
  law : (F.map : Param n m → Param n m) = blend g

def Shows (d : FramedCover n m X) (i j : IX m) (g : Chart (Model n)) (x : X) : Prop :=
  ∃ h : d.v i x ∈ g.map.source, d.a i j x = germ g (d.v i x) h

lemma shows_local {i j : IX m} {g : Chart (Model n)} {x : X}
    (hi : x ∈ d.U i) (hj : x ∈ d.U j) (h : Shows d i j g x) :
    ∀ᶠ y in 𝓝 x, Shows d i j g y := by
  obtain ⟨h,e⟩ := h
  have hU := ((d.isOpen i).inter (d.isOpen j)).mem_nhds (show x ∈ d.U i ∩ d.U j from ⟨hi,hj⟩)
  have hc := (d.ca i j).continuousAt hU
  have hg : d.a i j x ∈ range (sheet g) := ⟨⟨d.v i x,h⟩,e.symm⟩
  filter_upwards [hU,hc.eventually ((sheet_range_open g).eventually_mem hg)] with y hy he
  obtain ⟨z,hz⟩ := he
  have hzy : z.val = d.v i y := (congrArg src hz).trans (d.source _ _ _ hy.1 hy.2)
  exact ⟨hzy ▸ z.property,hz.symm.trans (germ_eq.mpr ⟨hzy,EventuallyEq.rfl⟩)⟩

lemma choose_chart {i j : IX m} {x : X} (hi : x ∈ d.U i) (hj : x ∈ d.U j) :
    ∃ g, Shows d i j g x := by
  obtain ⟨g,z,hz,h⟩ := represent (d.a i j x)
  have e : z = d.v i x := (congrArg src h).trans (d.source i j x hi hj)
  subst z
  exact ⟨g,hz,h.symm⟩

namespace Patch

structure Fits (p : Patch n m) (b : Buffer d) (x : X) : Prop where
  anchor_in : x ∈ d.U p.anchor
  includes : ∀ i, x ∈ b.L i → i ∈ p.labels
  open_mem : ∀ i ∈ p.labels, x ∈ d.U i
  represents : ∀ i ∈ p.labels, Shows d p.anchor i (p.g i) x
  dom : ∀ i, d.v p.anchor x ∈ (p.g i).map.source
  source : ((central d x).1,d.v p.anchor x) ∈ p.F.map.source

def root (p : Patch n m) (C : Param n m) := (p.F.map.symm C).2
def read (p : Patch n m) (i : IX m) (C : Param n m) := (p.g i).map (p.root C)

end Patch

end Front
end FiniteOrderTools.FiniteGerms
