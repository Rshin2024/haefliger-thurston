import FiniteCritical.HurPrism

/-! Gluing the sides and base of the prism. -/
noncomputable section
namespace FiniteOrderTools.Hur
open scoped Topology unitInterval
variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}

namespace Prism

abbrev Patch (k : ℕ) := S (k+1) ⊕ (Fin (k+2) × I × S k)

def patch (k : ℕ) : C(Patch k,Edge (k+1)) :=
  ⟨Sum.elim (fun z => ⟨(0,z),.inl rfl⟩)
    (fun a => ⟨(a.2.1,insert a.1 a.2.2),.inr ⟨a.1,insert_zero _ _⟩⟩),by
    apply continuous_sum_dom.mpr
    constructor
    · change Continuous (fun z : S (k+1) => (⟨(0,z),.inl rfl⟩ : Edge (k+1)))
      fun_prop
    apply continuous_prod_of_discrete_left.mpr
    intro i
    change Continuous (fun a : I × S k =>
      (⟨(a.1,insert i a.2),.inr ⟨i,insert_zero _ _⟩⟩ : Edge (k+1)))
    fun_prop⟩

lemma covers (k : ℕ) : Topology.IsQuotientMap (patch k) := by
  refine (patch k).continuous.isClosedMap.isQuotientMap (patch k).continuous ?_
  rintro ⟨⟨r,t⟩,h⟩
  change r = 0 ∨ Rim t at h
  rcases h with rfl | h
  · exact ⟨Sum.inl t,rfl⟩
  obtain ⟨i,z,rfl⟩ := rim_insert h
  exact ⟨Sum.inr (i,r,z),rfl⟩

abbrev D (Y : Type) [TopologicalSpace Y] (k : ℕ) :=
  C(S k,Y) → C(I × S k,Y)
def Starts (d : D Y k) : Prop := ∀ f t, d f (0,t) = f t
def Fitted (d : D Y k) : Prop :=
  ∀ (f : C(S (k+1),Y)) (i j : Fin (k+2)) (s t : S k), insert i s = insert j t →
    ∀ r, d (face i f) (r,s) = d (face j f) (r,t)
def Respects (e : D Y (k+1)) (d : D Y k) : Prop :=
  ∀ f i r s, e f (r,insert i s) = d (face i f) (r,s)

def patches (d : D Y k) (f : C(S (k+1),Y)) : C(Patch k,Y) :=
  ⟨Sum.elim f (fun a => d (face a.1 f) a.2),by
    apply continuous_sum_dom.mpr
    exact ⟨f.continuous,continuous_prod_of_discrete_left.mpr
      (fun i => (d (face i f)).continuous)⟩⟩

lemma compatible {d : D Y k} (hd : Starts d) (hf : Fitted d)
    (f : C(S (k+1),Y)) : Function.FactorsThrough (patches d f) (patch k) := by
  intro a b h
  have he : (patch k a).val = (patch k b).val := congrArg Subtype.val h
  rcases a with a|⟨i,r,s⟩ <;> rcases b with b|⟨j,u,t⟩
  · exact congrArg f (congrArg Prod.snd he)
  · change (0,a) = (u,insert j t) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact (hd (face j f) t).symm
  · change (r,insert i s) = (0,b) at he
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj he
    exact hd (face i f) s
  change (r,insert i s) = (u,insert j t) at he
  obtain ⟨rfl,hst⟩ := Prod.mk.inj he
  exact hf f i j s t hst r

def extend {d : D Y k} (hd : Starts d) (hf : Fitted d) : D Y (k+1) :=
  fun f => ((covers k).lift (patches d f) (compatible hd hf f)).comp (retract (k+1))

lemma on_patch {d : D Y k} (hd : Starts d) (hf : Fitted d)
    (f : C(S (k+1),Y)) (z : Patch k) :
    extend hd hf f (patch k z).val = patches d f z := by
  unfold extend
  rw [ContinuousMap.comp_apply,retract_fixed]
  exact DFunLike.congr_fun ((covers k).lift_comp (patches d f) (compatible hd hf f)) z

lemma extend_starts {d : D Y k} (hd : Starts d) (hf : Fitted d) :
    Starts (extend hd hf) := fun f t => on_patch hd hf f (.inl t)

lemma extend_respects {d : D Y k} (hd : Starts d) (hf : Fitted d) :
    Respects (extend hd hf) d := fun f i r t => on_patch hd hf f (.inr (i,r,t))

lemma Respects.fitted {d : D Y k} {e : D Y (k+1)} (h : Respects e d) :
    Fitted e := by
  intro f i j s t hst r
  by_cases hij : j = i
  · subst j
    rw [insert_injective i hst]
  obtain ⟨v,rfl⟩ := Fin.exists_succAbove_eq hij
  have hv : s.val v = 0 := by
    rw [←insert_other i s v,hst,insert_zero]
  obtain ⟨u,rfl⟩ := insert_of_zero v s hv
  have ht := insert_injective _ ((insert_swap i v u).trans hst)
  rw [←ht,h,h]
  have he : face v (face i f) = face (v.predAbove i) (face (i.succAbove v) f) := by
    ext a
    exact congrArg f (insert_swap i v a).symm
  rw [he]

def Fixes (d : D Y k) (y : Y) : Prop :=
  ∀ r t, d (ContinuousMap.const _ y) (r,t) = y

lemma extend_fixes {d : D Y k} (hd : Starts d) (hf : Fitted d) (hc : Fixes d y) :
    Fixes (extend hd hf) y := by
  intro r t
  let f : C(S (k+1),Y) := ContinuousMap.const _ y
  obtain ⟨z,hz⟩ := (covers k).surjective (retract (k+1) (r,t))
  unfold extend
  rw [ContinuousMap.comp_apply,←hz]
  have he : ((covers k).lift (patches d f) (compatible hd hf f)) (patch k z) = patches d f z :=
    DFunLike.congr_fun ((covers k).lift_comp (patches d f) (compatible hd hf f)) z
  refine he.trans ?_
  rcases z with z|⟨i,a,b⟩
  · rfl
  exact hc a b

end Prism

end FiniteOrderTools.Hur
