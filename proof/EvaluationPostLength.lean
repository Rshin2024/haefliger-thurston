import HopfRules
/-!
# Fixed product bounds for the tiny errors

Enlarge the two finite test sets to cover the recovery word, each
projected face letter, and every relator. This supplies the high-order
support of all tiny tests using just the ordinary letter estimates.
-/
noncomputable section
namespace HaefligerThurston.Post
open Hopf Hopf.Rewrite Summation

variable {X Y : Type} (P : Plan X Y)

theorem error_length (I : Finset X) (K : Finset Y) :
    ∃ (I' : Finset X) (K' : Finset Y) (L : ℕ), 1 ≤ L ∧
      ∀ {G : Type} [Group G] {base tiny : G → Prop}
        {a : G → X → G} {b : G → G → Y → G} {x y : G},
      P.PairTags I' K' base tiny a b x y →
        P.PairTags I K base (fun z => tiny z ∧ Bounded base L z) a b x y := by
  classical
  obtain ⟨S,m,hs⟩ := finite_word (freeVal P.u)
  obtain ⟨T,n,ht⟩ := finite_row P.v
  let U := K ∪ T ∪ I.image P.l ∪ I.image P.r ∪ I.image P.m
  let L := 2+m+n
  refine ⟨I ∪ S,U,L,by omega,?_⟩
  intro G _ base tiny a b x y h
  have hi (i) (e : i ∈ I) : i ∈ I ∪ S := Finset.mem_union.mpr (Or.inl e)
  have hj (j) (e : j ∈ K) : j ∈ U := by simp [U,e]
  have letter (f : X → Y) (hU : I.image f ⊆ U) (c : G → X → G) (z : G)
      (hz : ∀ i ∈ I ∪ S, base (c z i)) (i) (e : i ∈ I) :
      Bounded base L ((b x y (f i))⁻¹ * c z i) :=
    ((Bounded.var (h.binary _ (hU (Finset.mem_image_of_mem _ e)))).inv.mul
      (.var (hz _ (hi _ e)))).mono (by unfold L;omega)
  refine ⟨h.original,fun i e => h.unary₁ i (hi i e),fun i e => h.unary₂ i (hi i e),
    fun i e => h.product i (hi i e),fun j e => h.binary j (hj j e),
    ⟨h.recovery,?_⟩,?_,?_,?_,?_⟩
  · have e := (hs base (a x) (fun i hi => h.unary₁ i (Finset.mem_union.mpr (Or.inr hi)))).1
    rw [Plan.S,eval_val]
    exact (e.inv.mul (.var h.original)).mono (by unfold L;omega)
  · intro i e
    exact ⟨h.left i (hi i e),letter P.l (by intro j hj;simp [U,hj]) a x h.unary₁ i e⟩
  · intro i e
    exact ⟨h.right i (hi i e),letter P.r (by intro j hj;simp [U,hj]) a y h.unary₂ i e⟩
  · intro i e
    exact ⟨h.merge i (hi i e),letter P.m (by intro j hj;simp [U,hj]) a (x*y) h.product i e⟩
  · intro w hw
    have hT (j) (hj : j ∈ T) : base (b x y j) := h.binary _ (by simp [U,hj])
    exact ⟨h.rel _ hw,((ht w hw).2 base (b x y) hT).1.mono (by unfold L;omega)⟩

end HaefligerThurston.Post
