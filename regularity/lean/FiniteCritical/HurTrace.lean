import FiniteCritical.HurSphere

/-!
A filled boundary contracts relative to the rim by the straight
homotopy to vertex zero. For homotopies on separate faces, trace the
path-valued maps and evaluate. Both constructions are pointwise in Y.
-/

noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval

variable {k : ℕ}

namespace SphereGlue

def tip (k : ℕ) : S (k+1) := stdSimplex.vertex 0

def slide (k : ℕ) : C(I × S k,S (k+1)) :=
  ⟨fun p => ⟨(1-p.1.val) • (globe k p.2).val + p.1.val • (tip k).val,
    convex_stdSimplex ℝ (Fin (k+2)) (globe k p.2).property (tip k).property
      (sub_nonneg.mpr p.1.property.2) p.1.property.1 (sub_add_cancel _ _)⟩, by
    apply Continuous.subtype_mk
    have r : Continuous (fun x : I × S k => x.1.val) := continuous_fst.subtype_val
    have f : Continuous (fun x : I × S k => (globe k x.2).val) :=
      ((globe k).continuous.comp continuous_snd).subtype_val
    exact ((continuous_const.sub r).smul f).add (r.smul continuous_const)⟩

lemma slide_zero (t : S k) : slide k (0,t) = globe k t := by
  apply Subtype.ext
  change (1-(0:ℝ)) • (globe k t).val + (0:ℝ) • (tip k).val = _
  simp

lemma slide_one (t : S k) : slide k (1,t) = tip k := by
  apply Subtype.ext
  change (1-(1:ℝ)) • (globe k t).val + (1:ℝ) • (tip k).val = _
  simp

lemma slide_rim (r : I) (t : S k) (ht : Rim t) : slide k (r,t) = tip k := by
  have e : globe k t = tip k := globe_vertex_eq t ht
  apply Subtype.ext
  change (1-r.val) • (globe k t).val + r.val • (tip k).val = _
  rw [e,← add_smul,sub_add_cancel,one_smul]

lemma rim_point (hk : 0 < k) : ∃ t : S k, Rim t := by
  let i : Fin (k+1) := ⟨1,by omega⟩
  have e : i ≠ 0 := by
    intro h
    have := congrArg Fin.val h
    change (1:ℕ) = 0 at this
    omega
  refine ⟨stdSimplex.vertex 0,i,?_⟩
  change (Pi.single 0 1 : Fin (k+1) → ℝ) i = 0
  rw [Pi.single_eq_of_ne e]

end SphereGlue

open SphereGlue

lemma trace_extension {Y : Type} [TopologicalSpace Y] {y : Y}
    {f : Fin (k+2) → C(S k,Y)} (hf : ∀ i, Based y (f i))
    (g : C(S (k+1),Y)) (hg : ∀ i, face i g = f i) (t : S k) :
    traceFaces hf t = g (globe k t) := by
  obtain ⟨i,u,h⟩ := rim_insert (globe_rim k t)
  exact (trace_eval hf t i u h.symm).trans
    ((ContinuousMap.congr_fun (hg i).symm u).trans (congrArg g h))

theorem trace_fill (hk : 0 < k) {Y : Type} [TopologicalSpace Y] {y : Y}
    {f : Fin (k+2) → C(S k,Y)} (hf : ∀ i, Based y (f i))
    (g : C(S (k+1),Y)) (hg : ∀ i, face i g = f i) :
    ∃ H : C(I × S k,Y), (∀ t, H (0,t) = traceFaces hf t) ∧
      (∀ t, H (1,t) = y) ∧ ∀ r t, Rim t → H (r,t) = y := by
  have h : g (tip k) = y := by
    obtain ⟨w,hw⟩ := rim_point hk
    have e : globe k w = tip k := globe_vertex_eq w hw
    rw [←e,←trace_extension hf g hg]
    exact trace_based hf w hw
  refine ⟨g.comp (slide k),?_,?_,?_⟩
  · exact fun t => (congrArg g (slide_zero t)).trans (trace_extension hf g hg t).symm
  · exact fun t => (congrArg g (slide_one t)).trans h
  · exact fun r t ht => (congrArg g (slide_rim r t ht)).trans h

theorem trace_rel {Y : Type} [TopologicalSpace Y] {y : Y}
    {f g : Fin (k+2) → C(S k,Y)} (hf : ∀ i, Based y (f i))
    (hg : ∀ i, Based y (g i))
    (E : ∀ i, ∃ H : C(I × S k,Y), (∀ t, H (0,t) = f i t) ∧
      (∀ t, H (1,t) = g i t) ∧ ∀ r t, Rim t → H (r,t) = y) :
    ∃ H : C(I × S k,Y), (∀ t, H (0,t) = traceFaces hf t) ∧
      (∀ t, H (1,t) = traceFaces hg t) ∧ ∀ r t, Rim t → H (r,t) = y := by
  choose U a b c using E
  let F : Fin (k+2) → C(S k,C(I,Y)) :=
    fun i => ((U i).comp ContinuousMap.prodSwap).curry
  have hF : ∀ i, Based (ContinuousMap.const I y) (F i) :=
    fun i t ht => ContinuousMap.ext (fun r => c i r t ht)
  refine ⟨(traceFaces hF).uncurry.comp ContinuousMap.prodSwap,?_,?_,?_⟩
  · intro t
    obtain ⟨i,u,h⟩ := rim_insert (globe_rim k t)
    change traceFaces hF t 0 = _
    rw [trace_eval hF t i u h.symm,trace_eval hf t i u h.symm]
    exact a i u
  · intro t
    obtain ⟨i,u,h⟩ := rim_insert (globe_rim k t)
    change traceFaces hF t 1 = _
    rw [trace_eval hF t i u h.symm,trace_eval hg t i u h.symm]
    exact b i u
  · exact fun r t ht => ContinuousMap.congr_fun (trace_based hF t ht) r

end FiniteOrderTools.Hur

