import Uniform.Forget
import Audit.Etale
import Audit.Germ

/-! The change of regularity is the inclusion of an open subgroupoid.
The assertion about open embeddings here is degreewise. -/

noncomputable section
namespace RegularityProfile.Audit
open Topology

variable {R S : Regularity} (h : R.val ≤ S.val) {n k : ℕ}

theorem forget_arrow_injective (n : ℕ) : Function.Injective (Forget.arrow (n := n) h) := by
  intro a b e
  obtain ⟨f,x,hx,rfl⟩ := represent a
  obtain ⟨g,y,hy,rfl⟩ := represent b
  exact germ_eq.mpr ((@germ_eq R n (Forget.chart h f) (Forget.chart h g) x y hx hy).mp e)

theorem forget_arrow_openEmbedding (n : ℕ) : IsOpenEmbedding (Forget.arrow (n := n) h) :=
  (localHomeomorph_of_sheets (F := Forget.arrow (n := n) h)
    (fun f => @sheet_open R n (Forget.chart h f))).isOpenEmbedding_of_injective
      (forget_arrow_injective h n)

theorem forget_composite_iff {a b c : @Arrow S n} :
    @Composite R n (Forget.arrow h a) (Forget.arrow h b) (Forget.arrow h c) ↔
      Composite a b c := by
  refine ⟨fun e => ?_, Forget.composite h⟩
  have hm := @composite_match R n _ _ _ e
  rw [Forget.arrow_target, Forget.arrow_source] at hm
  obtain ⟨l,hl⟩ := composite_exists hm
  exact (forget_arrow_injective h n (@composite_unique R n _ _ _ _ (Forget.composite h hl) e)) ▸ hl

theorem forget_nerve_range (y : @GermNerve R n k) :
    y ∈ Set.range (Forget.nerve h) ↔ ∀ i j, y.val.2 i j ∈ Set.range (Forget.arrow h) := by
  constructor
  · rintro ⟨x,rfl⟩ i j
    exact ⟨x.val.2 i j,rfl⟩
  intro hy
  choose v hv using hy
  refine ⟨⟨(y.val.1,v), ?_, ?_, ?_⟩,Subtype.ext (Prod.ext rfl (funext fun i => funext (hv i)))⟩
  · intro i j
    have e := y.property.1 i j
    rw [← hv i j, Forget.arrow_source, Forget.arrow_target] at e
    exact e
  · intro i
    apply forget_arrow_injective h n
    exact (hv i i).trans ((y.property.2.1 i).trans (Forget.arrow_id h _).symm)
  · intro i j l
    apply (forget_composite_iff h).mp
    change @Composite R n (Forget.arrow h (v i j)) (Forget.arrow h (v j l)) (Forget.arrow h (v i l))
    rw [hv, hv, hv]
    exact y.property.2.2 i j l

theorem forget_nerve_openEmbedding (n k : ℕ) :
    IsOpenEmbedding (Forget.nerve (n := n) (k := k) h) := by
  have hu : IsEmbedding (fun p : (V k → E n) × (V k → V k → @Arrow S n) =>
      (p.1, fun i j => Forget.arrow h (p.2 i j))) :=
    IsEmbedding.id.prodMap (IsEmbedding.piMap fun _ => IsEmbedding.piMap fun _ =>
      (forget_arrow_openEmbedding h n).isEmbedding)
  refine ⟨IsEmbedding.of_comp (Forget.nerve_continuous h n k) continuous_subtype_val
    (hu.comp IsEmbedding.subtypeVal), ?_⟩
  have e : Set.range (Forget.nerve (n := n) (k := k) h) =
      ⋂ i, ⋂ j, {y : @GermNerve R n k | y.val.2 i j ∈ Set.range (Forget.arrow h)} := by
    ext y
    simp only [forget_nerve_range, Set.mem_iInter, Set.mem_ofPred_eq]
  rw [e]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
    (forget_arrow_openEmbedding h n).isOpen_range.preimage
      ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val.snd))

end RegularityProfile.Audit
