import Audit.EtaleCore

/-! # Groupoid operations on the quotient in Uniform.Question

Composition is in source-to-target order. Its value on unmatched arguments
is arbitrary. The graph on matching pairs is exactly Composite.
-/

noncomputable section
namespace RegularityProfile.Audit
open Filter
open scoped Topology

variable [Regularity] {n : ℕ}

theorem composite_exists {a b : Arrow n} (e : target a = source b) :
    ∃ c, Composite a b c := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  obtain ⟨g,y,j,rfl⟩ := represent b
  change f.val x = y at e
  subst y
  exact ⟨_,f,g,x,h,j,rfl,rfl,rfl⟩

theorem composite_match {a b c : Arrow n} (h : Composite a b c) :
    target a = source b := by
  obtain ⟨f,g,x,h,j,rfl,rfl,rfl⟩ := h
  rfl

private theorem agree_then {f g u v : Chart n} {x : E n} (h : x ∈ f.val.source)
    (e : f.val =ᶠ[𝓝 x] u.val) (w : g.val =ᶠ[𝓝 (f.val x)] v.val) :
    (thenMap f g).val =ᶠ[𝓝 x] (thenMap u v).val := by
  have hc : ContinuousAt f.val x := f.val.continuousAt h
  filter_upwards [e,hc.eventually w] with y hy hw
  change g.val (f.val y) = v.val (u.val y)
  change g.val (f.val y) = v.val (f.val y) at hw
  rw [hw,hy]

theorem composite_unique {a b c d : Arrow n} (h : Composite a b c)
    (j : Composite a b d) : c = d := by
  obtain ⟨f,g,x,h,h',rfl,rfl,rfl⟩ := h
  obtain ⟨u,v,y,j,j',e,w,rfl⟩ := j
  obtain ⟨rfl,he⟩ := germ_eq.mp e
  exact germ_eq.mpr ⟨rfl,agree_then h he (germ_eq.mp w).2⟩

open scoped Classical in
def compG (a b : Arrow n) : Arrow n :=
  if e : target a = source b then (composite_exists e).choose else a

theorem compG_sound {a b : Arrow n} (e : target a = source b) :
    Composite a b (compG a b) := by
  rw [compG,dite_eq_left e]
  exact (composite_exists e).choose_spec

theorem compG_eq {a b c : Arrow n} (h : Composite a b c) : compG a b = c :=
  composite_unique (compG_sound (composite_match h)) h

theorem composite_iff {a b c : Arrow n} :
    Composite a b c ↔ target a = source b ∧ compG a b = c := by
  refine ⟨fun h => ⟨composite_match h,compG_eq h⟩,?_⟩
  rintro ⟨h,rfl⟩
  exact compG_sound h

theorem compG_germ (f g : Chart n) (x : E n) (h : x ∈ f.val.source)
    (j : f.val x ∈ g.val.source) :
    compG (germ f x h) (germ g (f.val x) j) = germ (thenMap f g) x ⟨h,j⟩ :=
  compG_eq ⟨f,g,x,h,j,rfl,rfl,rfl⟩

@[simp] theorem source_compG {a b : Arrow n} (e : target a = source b) :
    source (compG a b) = source a := by
  obtain ⟨f,g,x,h,j,ha,_,he⟩ := compG_sound e
  rw [he,ha]
  rfl

@[simp] theorem target_compG {a b : Arrow n} (e : target a = source b) :
    target (compG a b) = target b := by
  obtain ⟨f,g,x,h,j,_,hb,he⟩ := compG_sound e
  rw [he,hb]
  rfl

@[simp] theorem compG_identity (a : Arrow n) :
    compG a (identity (target a)) = a := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  exact (compG_germ f (trivial n) x h (Set.mem_univ _)).trans
    (germ_eq.mpr ⟨rfl,EventuallyEq.rfl⟩)

@[simp] theorem identity_compG (a : Arrow n) :
    compG (identity (source a)) a = a := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  exact (compG_germ (trivial n) f x (Set.mem_univ _) h).trans
    (germ_eq.mpr ⟨rfl,EventuallyEq.rfl⟩)

theorem compG_assoc {a b c : Arrow n} (e : target a = source b) (w : target b = source c) :
    compG (compG a b) c = compG a (compG b c) := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  obtain ⟨g,y,j,rfl⟩ := represent b
  obtain ⟨u,z,l,rfl⟩ := represent c
  change f.val x = y at e
  change g.val y = z at w
  subst z y
  have he : germ (thenMap (thenMap f g) u) x ⟨⟨h,j⟩,l⟩ =
      germ (thenMap f (thenMap g u)) x ⟨h,⟨j,l⟩⟩ :=
    germ_eq.mpr ⟨rfl,EventuallyEq.rfl⟩
  rw [compG_germ f g,compG_germ g u]
  exact (compG_germ (thenMap f g) u x ⟨h,j⟩ l).trans
    (he.trans (compG_germ f (thenMap g u) x h ⟨j,l⟩).symm)

def invChart (f : Chart n) : Chart n := ⟨f.val.symm,f.property.2,f.property.1⟩

private theorem agree_inverse {f g : Chart n} {x y : E n} (h : x ∈ f.val.source)
    (j : y ∈ g.val.source) (e : x = y) (w : f.val =ᶠ[𝓝 x] g.val) :
    germ (invChart f) (f.val x) (f.val.map_source h) =
      germ (invChart g) (g.val y) (g.val.map_source j) := by
  subst y
  refine germ_eq.mpr ⟨w.eq_of_nhds,?_⟩
  have ht : Tendsto f.val.symm (𝓝 (f.val x)) (𝓝 x) := by
    have a := f.val.symm.continuousAt (f.val.map_source h)
    simpa only [f.val.left_inv h] using a.tendsto
  filter_upwards [f.val.open_target.mem_nhds (f.val.map_source h),
    ht.eventually w,ht.eventually (g.val.open_source.mem_nhds j)] with z hz he hu
  change f.val.symm z = g.val.symm z
  change f.val (f.val.symm z) = g.val (f.val.symm z) at he
  exact (g.val.left_inv hu).symm.trans (congrArg g.val.symm
    (he.symm.trans (f.val.right_inv hz)))

def invG : Arrow n → Arrow n :=
  Quot.lift (fun a : Sample n =>
    germ (invChart a.1) (a.1.val a.2.val) (a.1.val.map_source a.2.property))
    (fun a b h => agree_inverse a.2.property b.2.property h.1 h.2)

@[simp] theorem invG_germ (f : Chart n) (x : E n) (h : x ∈ f.val.source) :
    invG (germ f x h) = germ (invChart f) (f.val x) (f.val.map_source h) := rfl

@[simp] theorem source_invG (a : Arrow n) : source (invG a) = target a := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  rfl

@[simp] theorem target_invG (a : Arrow n) : target (invG a) = source a := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  exact f.val.left_inv h

@[simp] theorem invG_invG (a : Arrow n) : invG (invG a) = a := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  refine (invG_germ (invChart f) (f.val x) (f.val.map_source h)).trans ?_
  exact germ_eq.mpr ⟨f.val.left_inv h,EventuallyEq.rfl⟩

@[simp] theorem compG_invG (a : Arrow n) :
    compG a (invG a) = identity (source a) := by
  obtain ⟨f,x,h,rfl⟩ := represent a
  refine (compG_germ f (invChart f) x h (f.val.map_source h)).trans ?_
  refine germ_eq.mpr ⟨rfl,?_⟩
  filter_upwards [f.val.open_source.mem_nhds h] with y hy
  exact f.val.left_inv hy

@[simp] theorem invG_compG (a : Arrow n) :
    compG (invG a) a = identity (target a) := by
  simpa only [invG_invG,source_invG] using compG_invG (invG a)

end RegularityProfile.Audit
