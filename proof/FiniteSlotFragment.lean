import FiniteSlotReady

/-!
# Finite-slot fragmentation on actual integral chains

For all sufficiently large depths the sum of the labelled gap pieces
is homologous to the input. The common prism is a homotopy on both
cycles and prescribed fillings. Gap pieces need not be cycles.
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Trees
open Placement.Linear Placement.Linear.Model
open Refinement Refinement.Tuples Diagram Diagram.Grid Filter Topology

variable {n k : ℕ} {M : Model}
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {B : Type} [Fintype B] [Nonempty B] (A : Action M) (s : Selectors E B)

def fragment (k : ℕ) := (cut A s).comp ((combined A).subdivision k)
def part (i : B) (k : ℕ) := (chunk A s i).comp ((combined A).subdivision k)
def hom (k : ℕ) := (trace A s).comp ((combined A).subdivision k) - (combined A).prism k

lemma sum (k : ℕ) (z : (slots E M).A) : ∑ i, part A s i k z = fragment A s k z :=
  decompose A s _

lemma chunk_gap (i : B) (c : n < Fintype.card B) {z : (slots E M).A}
    (hz : z ∈ (slots E M).block n) :
    chunk A s i z ∈ span (slots E M) n (fun x => ∀ t, ∀ y ∈ s.region i, x.1.val t y = y) := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [chunk_gen]
  apply read_support A (s.chunk_width i c List.length_ofFn) (fun _ h => h.2.1)
  intro v hv
  apply span_gen
  intro t y hy
  apply fixed
  exact fun j l => hv.1 _ (List.mem_ofFn.mpr ⟨j,rfl⟩) _ (List.mem_ofFn.mpr ⟨l,rfl⟩) _ hy

lemma part_gap (i : B) (k : ℕ) (c : n < Fintype.card B) {z : (slots E M).A}
    (hz : z ∈ (slots E M).block n) :
    part A s i k z ∈ span (slots E M) n (fun x => ∀ t, ∀ y ∈ s.region i, x.1.val t y = y) :=
  chunk_gap A s i c ((combined A).subdivision_block hz k)

lemma hom_block (k : ℕ) {z : (slots E M).A} (hz : z ∈ (slots E M).block n) :
    hom A s k z ∈ (slots E M).block (n+1) :=
  AddSubgroup.sub_mem _ (trace_block A s ((combined A).subdivision_block hz k))
    ((combined A).prism_block hz k)

lemma cut_d {z : (slots E M).A} (hz : z ∈ ready s.weights M (n+1) (n+2)) :
    (slots E M).d (cut A s z) = cut A s ((slots E M).d z) := by
  apply eq_of_span (f:=(slots E M).d.comp (cut A s)) (g:=(cut A s).comp (slots E M).d) _ hz
  rintro _ ⟨x,h,rfl⟩
  exact cut_d_gen A s x (fun m hm => h m (Nat.le_succ_of_le hm))

lemma trace_boundary {z : (slots E M).A} (hz : z ∈ ready s.weights M (n+1) (n+2)) :
    (slots E M).d (trace A s z) + trace A s ((slots E M).d z) = z - cut A s z := by
  apply eq_of_span (f:=(slots E M).d.comp (trace A s) + (trace A s).comp (slots E M).d)
    (g:=AddMonoidHom.id (slots E M).A - cut A s) _ hz
  rintro _ ⟨x,h,rfl⟩
  exact trace_gen_boundary A s x h

theorem identity {z : (slots E M).A} (hz : z ∈ (slots E M).block (n+1))
    (hk : (combined A).subdivision k z ∈ ready s.weights M (n+1) (n+2)) :
    (slots E M).d (fragment A s k z) = fragment A s k ((slots E M).d z) ∧
    (slots E M).d (hom A s k z) + hom A s k ((slots E M).d z) = z - fragment A s k z := by
  have e := trace_boundary A s hk
  have g := (combined A).prism_boundary hz k
  unfold fragment hom
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,cut_d A s hk,
    (combined A).subdivision_d hz k]
  refine ⟨rfl,?_⟩
  rw [AddMonoidHom.sub_apply,AddMonoidHom.sub_apply,AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply,map_sub,sub_add_sub_comm,← (combined A).subdivision_d hz k,e,g]
  abel

variable [FiniteDimensional ℝ E]

theorem eventually_identity (h : ∀ w ∈ s.weights, Good w) {z : (slots E M).A}
    (hz : z ∈ (slots E M).block (n+1)) :
    ∀ᶠ k : ℕ in atTop,
    (slots E M).d (fragment A s k z) = fragment A s k ((slots E M).d z) ∧
    (slots E M).d (hom A s k z) + hom A s k ((slots E M).d z) = z - fragment A s k z := by
  filter_upwards [eventually_ready A h hz (n+2)] with k hk
  exact identity A s hz hk

theorem cycles (h : ∀ w ∈ s.weights, Good w) (c : n+1 < Fintype.card B)
    {z : (slots E M).A} (hz : z ∈ (slots E M).block (n+1)) (hd : (slots E M).d z = 0) :
    ∀ᶠ k : ℕ in atTop,
      (∀ i, part A s i k z ∈ span (slots E M) (n+1)
        (fun x => ∀ t, ∀ y ∈ s.region i, x.1.val t y = y)) ∧
      hom A s k z ∈ (slots E M).block (n+2) ∧
      (slots E M).d (∑ i, part A s i k z) = 0 ∧
      (slots E M).d (hom A s k z) = z - ∑ i, part A s i k z := by
  filter_upwards [eventually_identity A s h hz] with k hk
  rw [hd,map_zero,map_zero,add_zero] at hk
  rw [sum]
  exact ⟨fun i => part_gap A s i k c hz,hom_block A s k hz,hk⟩

end HaefligerThurston.FiniteSlot.Trees
