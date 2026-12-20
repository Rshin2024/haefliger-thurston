import EvaluationPostBudgets
/-!
# Finite extraction and transport into a single concrete group
-/
noncomputable section
namespace HaefligerThurston.Post
open Rapid Evaluation Width Smooth Filter Hopf Summation
variable {ι X Y G H : Type} [Fintype ι] [DecidableEq ι] [Group G] [Group H]
  {d n : ℕ} {B : ℕ → Param → ℝ}

structure Cut (P : Rewrite.Plan X Y) (I : Finset X) (K : Finset Y) (base tiny : G → Prop)
    (x : G) (a b c : X → G) (f : Y → G) : Prop where
  original : base x
  first : ∀ i ∈ I, base (a i)
  second : ∀ i ∈ I, base (b i)
  product : ∀ i ∈ I, base (c i)
  pair : ∀ i ∈ K, base (f i)
  recovery : tiny ((val (P.S a))⁻¹ * x)
  left : ∀ i ∈ I, tiny ((f (P.l i))⁻¹ * a i)
  right : ∀ i ∈ I, tiny ((f (P.r i))⁻¹ * b i)
  merge : ∀ i ∈ I, tiny ((f (P.m i))⁻¹ * c i)
  rel : ∀ e ∈ P.v, tiny (FreeGroup.lift f e.2)

variable {P : Rewrite.Plan X Y}

theorem Tagged.cut {x : Family ι} {a b c : X → Family ι} {f : Y → Family ι}
    (h : Tagged P n x a b c f) (hn : 0 < n) (I : Finset X) (K : Finset Y) (r : ℕ) :
    ∃ d B, Price B ∧ ∀ᶠ p in near ι,
      Cut P I K (fun y => Basic d B r p (y p)) (fun y => Fine n r p (y p)) x a b c f := by
  classical
  let S := ({x} : Finset (Family ι)) ∪ I.image a ∪ I.image b ∪ I.image c ∪ K.image f
  have hs (g) (hg : g ∈ S) : Ordinary g := by
    simp only [S,Finset.mem_union,Finset.mem_singleton,Finset.mem_image] at hg
    rcases hg with (((rfl|⟨i,_,rfl⟩)|⟨i,_,rfl⟩)|⟨i,_,rfl⟩)|⟨i,_,rfl⟩
    · exact h.original
    · exact h.first _
    · exact h.second _
    · exact h.product _
    · exact h.pair _
  let L := ({(val (P.S a))⁻¹*x} : Finset (Family ι)) ∪ I.image (fun i => (f (P.l i))⁻¹ * a i)
    ∪ I.image (fun i => (f (P.r i))⁻¹ * b i) ∪ I.image (fun i => (f (P.m i))⁻¹ * c i)
    ∪ P.v.toFinset.image (fun p => FreeGroup.lift f p.2)
  have ht (g) (hg : g ∈ L) : Tiny n g := by
    simp only [L,Finset.mem_union,Finset.mem_singleton,Finset.mem_image,List.mem_toFinset] at hg
    rcases hg with (((rfl|⟨i,_,rfl⟩)|⟨i,_,rfl⟩)|⟨i,_,rfl⟩)|⟨i,hi,rfl⟩
    · exact h.recovery
    · exact h.call.left _
    · exact h.call.right _
    · exact h.call.merge _
    · exact h.call.rel _ hi
  obtain ⟨d,B,hb,he⟩ := Ordinary.on_finset S hs r
  refine ⟨d,B,hb,?_⟩
  filter_upwards [he,Tiny.on_finset L hn ht r] with p hp hq
  constructor
  · exact hp _ (by simp [S])
  · intro i hi;exact hp _ (by simp [S,Finset.mem_image];grind)
  · intro i hi;exact hp _ (by simp [S,Finset.mem_image];grind)
  · intro i hi;exact hp _ (by simp [S,Finset.mem_image];grind)
  · intro i hi;exact hp _ (by simp [S,Finset.mem_image];grind)
  · exact hq _ (by simp [L])
  · intro i hi;exact hq _ (by simp [L,Finset.mem_image];grind)
  · intro i hi;exact hq _ (by simp [L,Finset.mem_image];grind)
  · intro i hi;exact hq _ (by simp [L,Finset.mem_image];grind)
  · intro e he;exact hq _ (by simp [L,Finset.mem_image];grind)

namespace Cut
variable {I : Finset X} {K : Finset Y} {base tiny : G → Prop}
    {x : G} {a b c : X → G} {f : Y → G}

lemma map_lift (φ : G →* H) (f : Y → G) (w : FreeGroup Y) :
    φ (FreeGroup.lift f w) = FreeGroup.lift (φ ∘ f) w := by
  have e : φ.comp (FreeGroup.lift f) = FreeGroup.lift (φ ∘ f) := by
    apply FreeGroup.ext_hom;intro i;simp
  exact DFunLike.congr_fun e w

lemma map_S (φ : G →* H) (P : Rewrite.Plan X Y) (a : X → G) :
    φ (val (P.S a)) = val (P.S (φ ∘ a)) := by
  rw [Rewrite.Plan.S,Rewrite.Plan.S,Rewrite.eval_val,Rewrite.eval_val,map_lift]

theorem pairTags (h : Cut P I K base tiny x a b c f)
    (φ : G →* H) {low err : H → Prop}
    (hL : ∀ z, base z → low (φ z)) (hE : ∀ z, tiny z → err (φ z))
    (A : H → X → H) (B : H → H → Y → H) {u v : H}
    (hx : φ x = u) (ha : φ ∘ a = A u) (hb : φ ∘ b = A v)
    (hc : φ ∘ c = A (u*v)) (hf : φ ∘ f = B u v) :
    P.PairTags I K low err A B u v := by
  constructor
  · rw [←hx];exact hL _ h.original
  · intro i hi; rw [←ha];exact hL _ (h.first i hi)
  · intro i hi; rw [←hb];exact hL _ (h.second i hi)
  · intro i hi; rw [←hc];exact hL _ (h.product i hi)
  · intro i hi; rw [←hf];exact hL _ (h.pair i hi)
  · have e := hE _ h.recovery
    rwa [map_mul,map_inv,map_S,hx,ha] at e
  · intro i hi;have e := hE _ (h.left _ hi)
    rw [←hf,←ha];rwa [map_mul,map_inv] at e
  · intro i hi;have e := hE _ (h.right _ hi)
    rw [←hf,←hb];rwa [map_mul,map_inv] at e
  · intro i hi;have e := hE _ (h.merge _ hi)
    rw [←hf,←hc];rwa [map_mul,map_inv] at e
  · intro e he;have q := hE _ (h.rel _ he)
    rwa [map_lift,hf] at q

end Cut
end HaefligerThurston.Post
