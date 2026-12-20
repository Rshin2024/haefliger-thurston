import FiniteSlotAxes

/-!
# Componentwise isomorphisms and lower vanishing for a binary product
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Product
open Placement.Linear (Model)
open Placement.Linear.Model
open Assembly

variable {M N L M' N' L' : Model} {n p : ℕ}
  (F : Product M N L)

lemma parts (low : Basis.AcyclicBelow M.complex (n+1)) (z : L.complex.H (n+1)) :
    F.axis₁.chain.map _ (F.first.chain.map _ z) +
      F.axis₂.chain.map _ (F.second.chain.map _ z) = z := by
  obtain ⟨x,rfl⟩ := L.complex.cls_surj _ z
  have e := F.split low (L.complex.cls _ x)
  have e₁ : F.axis₁.chain.map _ (F.first.chain.map _ (L.complex.cls _ x)) =
      F.left.chain.map _ (L.complex.cls _ x) := by
    rw [ChainMap.map_cls,ChainMap.map_cls,ChainMap.map_cls]
    apply congrArg (L.complex.cls _)
    exact Subtype.ext (Map.comp_linear F.first F.axis₁ x.val).symm
  have e₂ : F.axis₂.chain.map _ (F.second.chain.map _ (L.complex.cls _ x)) =
      F.right.chain.map _ (L.complex.cls _ x) := by
    rw [ChainMap.map_cls,ChainMap.map_cls,ChainMap.map_cls]
    apply congrArg (L.complex.cls _)
    exact Subtype.ext (Map.comp_linear F.second F.axis₂ x.val).symm
  rw [e₁,e₂,e]

include F in
lemma lower (h : Basis.AcyclicBelow M.complex p) (k : Basis.AcyclicBelow N.complex p) :
    Basis.AcyclicBelow L.complex p := by
  rintro (_|n) hn hp
  · exact False.elim (Nat.lt_irrefl _ hn)
  have e : ∀ z : L.complex.H (n+1), z = 0 := by
    intro z
    have t := F.parts (fun i a b => h i a (b.trans hp)) z
    rw [(h _ hn hp).elim (F.first.chain.map _ z) 0,
      (k _ hn hp).elim (F.second.chain.map _ z) 0,map_zero,map_zero,add_zero] at t
    exact t.symm
  exact ⟨fun x y => (e x).trans (e y).symm⟩

variable (G : Product M' N' L') (a : Map M M') (b : Map N N') (f : Map L L')

def Transports := ∀ k (x : M.obj k) (y : N.obj k),
  f.f (F.mix.pair x y) = G.mix.pair (a.f x) (b.f y)

variable {F G a b f}

lemma Transports.first (h : F.Transports G a b f) (z : L.complex.H n) :
    G.first.chain.map n (f.chain.map n z) = a.chain.map n (F.first.chain.map n z) := by
  obtain ⟨v,rfl⟩ := L.complex.cls_surj n z
  rw [ChainMap.map_cls,ChainMap.map_cls,ChainMap.map_cls,ChainMap.map_cls]
  apply congrArg (M'.complex.cls _)
  apply Subtype.ext
  apply on_gen (f:=G.first.linear.comp f.linear) (g:=a.linear.comp F.first.linear)
  intro i x
  have e := h i (F.first.f x) (F.second.f x)
  rw [F.reconstruct] at e
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,
    Map.linear_gen,Map.linear_gen,e,G.proj₁]

lemma Transports.axis₁ (h : F.Transports G a b f) (z : M.complex.H n) :
    f.chain.map n (F.axis₁.chain.map n z) = G.axis₁.chain.map n (a.chain.map n z) := by
  obtain ⟨v,rfl⟩ := M.complex.cls_surj n z
  rw [ChainMap.map_cls,ChainMap.map_cls,ChainMap.map_cls,ChainMap.map_cls]
  apply congrArg (L'.complex.cls _)
  apply Subtype.ext
  apply on_gen (f:=f.linear.comp F.axis₁.linear) (g:=G.axis₁.linear.comp a.linear)
  intro i x
  have e := h i x (N.base i)
  rw [b.based] at e
  rw [AddMonoidHom.comp_apply,AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,
    Map.linear_gen,Map.linear_gen]
  exact congrArg gen e

lemma Transports.swap (h : F.Transports G a b f) :
    (FiniteSlot.swap F).Transports (FiniteSlot.swap G) b a f :=
  fun i x y => h i y x

theorem Transports.bijective (h : F.Transports G a b f)
    (u : Basis.AcyclicBelow M.complex (n+1)) (v : Basis.AcyclicBelow M'.complex (n+1))
    (ha : Function.Bijective (a.chain.map (n+1))) (hb : Function.Bijective (b.chain.map (n+1))) :
    Function.Bijective (f.chain.map (n+1)) := by
  constructor
  · intro x y e
    have h₁ : F.first.chain.map _ x = F.first.chain.map _ y := by
      apply ha.1
      rw [← h.first,← h.first,e]
    have h₂ : F.second.chain.map _ x = F.second.chain.map _ y := by
      apply hb.1
      exact (h.swap.first x).symm.trans ((congrArg (G.second.chain.map _) e).trans (h.swap.first y))
    exact (F.parts u x).symm.trans (by rw [h₁,h₂,F.parts u])
  intro z
  obtain ⟨x,hx⟩ := ha.2 (G.first.chain.map _ z)
  obtain ⟨y,hy⟩ := hb.2 (G.second.chain.map _ z)
  refine ⟨F.axis₁.chain.map _ x + F.axis₂.chain.map _ y,?_⟩
  have ey : f.chain.map _ (F.axis₂.chain.map _ y) = G.axis₂.chain.map _ (b.chain.map _ y) :=
    h.swap.axis₁ y
  rw [map_add,h.axis₁,ey,hx,hy,G.parts v]

end HaefligerThurston.FiniteSlot.Product
