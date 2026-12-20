import FiniteDirect.Order
import FiniteDirect.GermBasic

/-! Composition of germs is well defined, in source-to-target order. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology unitInterval ContDiff
open Filter

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ}

def RepresentsProduct (a b c : Arrow E) : Prop :=
  ∃ (f g : Chart E) (x : E) (h : x ∈ f.map.source) (j : f.map x ∈ g.map.source),
    a = germ f x h ∧ b = germ g (f.map x) j ∧
      c = germ (f.thenMap g) x ⟨h,j⟩

lemma exists_product (a b : Arrow E) (e : tgt a = src b) :
    ∃ c, RepresentsProduct a b c := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  obtain ⟨g,y,j,rfl⟩ := represent b
  change f.map x = y at e
  subst y
  exact ⟨_,f,g,x,h,j,rfl,rfl,rfl⟩

lemma agree_comp {f g u v : Chart E} {x : E} (h : x ∈ f.map.source)
    (e : f.map =ᶠ[𝓝 x] u.map) (w : g.map =ᶠ[𝓝 (f.map x)] v.map) :
    (f.thenMap g).map =ᶠ[𝓝 x] (u.thenMap v).map := by
  have hm : ContinuousAt f.map x := f.map.continuousAt h
  filter_upwards [e,hm.eventually w] with y hy hw
  change g.map (f.map y) = v.map (u.map y)
  change g.map (f.map y) = v.map (f.map y) at hw
  rw [hw,hy]

lemma unique_product {a b c d : Arrow E} (h : RepresentsProduct a b c)
    (j : RepresentsProduct a b d) : c = d := by
  rcases h with ⟨f,g,x,h,h',rfl,rfl,rfl⟩
  rcases j with ⟨u,v,y,j,j',a,b,rfl⟩
  obtain ⟨rfl,e⟩ := germ_eq.mp a
  exact germ_eq.mpr ⟨rfl,agree_comp h e (germ_eq.mp b).2⟩

def comp (a b : Arrow E) (e : tgt a = src b) : Arrow E := (exists_product a b e).choose

lemma comp_prop (a b : Arrow E) (e : tgt a = src b) :
    RepresentsProduct a b (comp a b e) := (exists_product a b e).choose_spec

lemma comp_germ (f g : Chart E) (x : E) (h : x ∈ f.map.source) (j : f.map x ∈ g.map.source) :
    comp (germ f x h) (germ g (f.map x) j) rfl = germ (f.thenMap g) x ⟨h,j⟩ :=
  unique_product (comp_prop _ _ _) ⟨f,g,x,h,j,rfl,rfl,rfl⟩

@[simp] lemma src_comp (a b : Arrow E) (e : tgt a = src b) : src (comp a b e) = src a := by
  obtain ⟨f,g,x,h,j,ha,_,he⟩ := comp_prop a b e
  rw [he,ha]
  rfl

@[simp] lemma tgt_comp (a b : Arrow E) (e : tgt a = src b) : tgt (comp a b e) = tgt b := by
  obtain ⟨f,g,x,h,j,_,hb,he⟩ := comp_prop a b e
  rw [he,hb]
  rfl

@[simp] lemma comp_unit (a : Arrow E) :
    comp a (unit (tgt a)) rfl = a := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  have hx : f.map x ∈ (Chart.unit E).map.source := Set.mem_univ _
  exact (comp_germ f (Chart.unit E) x h hx).trans (germ_eq.mpr ⟨rfl,EventuallyEq.rfl⟩)

@[simp] lemma unit_comp (a : Arrow E) :
    comp (unit (src a)) a rfl = a := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  let g := Chart.unit E
  have hx : x ∈ g.map.source := Set.mem_univ _
  have hy : g.map x ∈ f.map.source := h
  exact (comp_germ g f x hx hy).trans (germ_eq.mpr ⟨rfl,EventuallyEq.rfl⟩)

lemma assoc (a b c : Arrow E) (e : tgt a = src b) (w : tgt b = src c) :
    comp (comp a b e) c (by rw [tgt_comp,w]) =
      comp a (comp b c w) (by rw [src_comp,e]) := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  obtain ⟨g,y,j,rfl⟩ := represent b
  obtain ⟨u,z,l,rfl⟩ := represent c
  change f.map x = y at e
  change g.map y = z at w
  subst z y
  have a := comp_prop (comp (germ f x h) (germ g (f.map x) j) rfl)
    (germ u _ l) (tgt_comp (germ f x h) (germ g (f.map x) j) rfl)
  have b := comp_prop (germ f x h) (comp (germ g (f.map x) j) (germ u _ l) rfl)
    (src_comp (germ g (f.map x) j) (germ u _ l) rfl).symm
  have he : germ ((f.thenMap g).thenMap u) x ⟨⟨h,j⟩,l⟩ =
      germ (f.thenMap (g.thenMap u)) x ⟨h,⟨j,l⟩⟩ := germ_eq.mpr ⟨rfl,EventuallyEq.rfl⟩
  exact (unique_product a ⟨f.thenMap g,u,x,⟨h,j⟩,l,comp_germ _ _ _ _ _,rfl,rfl⟩).trans
    (he.trans
    (unique_product b ⟨f,g.thenMap u,x,h,⟨j,l⟩,rfl,comp_germ _ _ _ _ _,rfl⟩).symm)

end FiniteOrderTools.FiniteGerms
