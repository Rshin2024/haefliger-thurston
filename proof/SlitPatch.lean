import SlitDisjoint

/-!
# Physical regions obtained by translation and finite union

No common center is required. The translation may vary by slot. The
cutoff derivatives of both signs remain unchanged by translation.
-/

noncomputable section
namespace HaefligerThurston.ThinArray.Slit
open Rapid Filter Real Set Metric
open scoped ContDiff

variable {I E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {a : Weight I}

structure Patch (a : Weight I) (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  area : Region a E
  localize : area.Cuttable
  grow : ∀ w v : Witness a, ∀ i, v.val i ≤ w.val i → ∀ R S : ℝ,
    0 ≤ R → R ≤ S → area.zone w R i ⊆ area.zone v S i

namespace Patch

variable (U V : Patch a E)

abbrev mark := U.area.mark

def union : Patch a E where
  area := U.area.union V.area
  localize := U.localize.union V.localize
  grow w v i e R S hr hs := union_subset_union (U.grow w v i e R S hr hs) (V.grow w v i e R S hr hs)

def translated (c : I → E) (A : Region a E) : Region a E where
  zone w R i := {x | x - c i ∈ A.zone w R i}
  grow := fun {_ _} e {_ _} hr hs i _ hx => A.grow e hr hs i hx
  slack w R hr := by
    obtain ⟨S,hs,hS⟩ := A.slack w R hr
    refine ⟨S,hs,?_⟩
    filter_upwards [hS] with i hi
    intro x hx y hy
    exact hi _ hx _ (by rwa [dist_sub_right])

lemma cut_shift (c : I → E) : (translated c U.area).Cuttable := by
  intro w R hr
  obtain ⟨S,u,hs,hu,he⟩ := U.localize w R hr
  have hv : CostField w (fun i z => u i (z-c i)) := by
    refine ⟨fun i => (hu.smooth i).comp (contDiff_id.sub contDiff_const),?_⟩
    intro n
    obtain ⟨b,hb,h⟩ := hu.norm n
    refine ⟨_,hb,?_⟩
    intro i z k hk
    rw [iteratedFDeriv_comp_sub]
    exact h i _ k hk
  refine ⟨S,_,hs,hv,?_⟩
  filter_upwards [he] with i hi
  obtain ⟨L,hL⟩ := hi.2.2
  exact ⟨fun _ hx => hi.1 _ hx,fun _ hx => hi.2.1 _ hx,L + ‖c i‖,
    fun x hx => (norm_le_norm_sub_add x (c i)).trans (add_le_add (hL _ hx) le_rfl)⟩

def shift (c : I → E) : Patch a E where
  area := translated c U.area
  localize := U.cut_shift c
  grow w v i e R S hr hs _ hx := U.grow w v i e R S hr hs hx

def Smaller := U.area.Subset V.area

variable {U V}

lemma Smaller.shift (h : U.Smaller V) (c : I → E) : (U.shift c).Smaller (V.shift c) :=
  fun w R hr i _ hx => h w R hr i hx

lemma Smaller.le (h : U.Smaller V) : U.mark ≤ V.mark := Region.Subset.le h

lemma Smaller.union {U' V' : Patch a E} (h : U.Smaller V) (k : U'.Smaller V') :
    (U.union U').Smaller (V.union V') :=
  fun w R hr i => union_subset_union (h w R hr i) (k w R hr i)

lemma Smaller.refl (U : Patch a E) : U.Smaller U := fun _ _ _ _ => Set.Subset.rfl

variable [FiniteDimensional ℝ E]

def fromShape (a : Weight I) (A : Shape I E) : Patch a E where
  area := A.solid a
  localize := A.cuttable a
  grow _ _ _ e _ _ hr hs := inter_subset_inter (closedBall_subset_closedBall hs) (A.data.grow e hr hs)

lemma union_mark (U V : Patch a E) : (U.union V).mark = U.mark ⊔ V.mark :=
  U.localize.mark_union _

end Patch
end HaefligerThurston.ThinArray.Slit
