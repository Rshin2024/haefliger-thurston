import FullSlotRepresentation

/-!
# Maps preserving the compact mark and all sheet observations
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup Assembly

variable {M N L : Model} {A : Action M} {C : Action N} {D : Action L} {J W : Type}
  {n p : ℕ} {P : Equations A J} {Q : Equations C J} {R : Equations D J}

structure Preserves (P : Equations A J) (Q : Equations C J) (F : Map M N) : Prop where
  compact : ∀ {n} {x y : M.obj n}, P.compact.same x y → Q.compact.same (F.f x) (F.f y)
  sheet : ∀ j, ∀ {n} {x y : M.obj n}, (P.sheet j).same x y → (Q.sheet j).same (F.f x) (F.f y)

lemma Test.maps {T : Test A} {S : Test C} {F : Map M N}
    (h : ∀ x y : M.obj n, T.same x y → S.same (F.f x) (F.f y))
    {z : M.A} (hz : z ∈ T.ker n) : F.linear z ∈ S.ker n := by
  apply map_of_span _ hz
  rintro _ ⟨x,y,e,rfl⟩
  rw [map_sub,Map.linear_gen,Map.linear_gen]
  exact pair_gen (R:=S.same) (h x y e)

namespace Preserves

variable {F : Map M N} {G : Map N L} (h : Preserves P Q F)

include h

lemma comp (k : Preserves Q R G) : Preserves P R (G.comp F) :=
  ⟨fun e => k.compact (h.compact e),fun j {_ _ _} e => k.sheet j (h.sheet j e)⟩

variable {H : J → AddSubgroup (FreeAbelianGroup W)}

lemma fit {z : Col W M} (hz : z ∈ P.fit H n) : F.linear.comp z ∈ Q.fit H n := by
  obtain ⟨a,b⟩ := (P.mem H).mp hz
  exact (Q.mem H).mpr ⟨fun w => Test.maps (F:=F) (fun _ _ e => h.compact e) (a w),
    fun j w hw => Test.maps (F:=F) (fun _ _ e => h.sheet j e) (b j w hw)⟩

def map (H : J → AddSubgroup (FreeAbelianGroup W)) :
    ChainMap (P.domain H).C (Q.domain H).C where
  f := applyTo F.linear
  grade _ _ hz := h.fit hz
  commute _ _ _ := AddMonoidHom.ext (fun _ => F.commute _)

lemma retract (k : Map N M) (hk : Preserves Q P k)
    (e : ∀ n, ∀ x : N.obj n, F.f (k.f x) = x) (hp : P.Fills n) : Q.Fills n := by
  intro W hW H
  apply ((Q.domain H).C.vanishes n).mpr
  intro z hz
  obtain ⟨v,hv,ev⟩ := ((P.domain H).C.vanishes n).mp (hp W H)
    ((hk.map H).onCycles n hz)
  refine ⟨F.linear.comp v,h.fit hv,?_⟩
  apply AddMonoidHom.ext
  intro w
  change N.d (F.linear (v w)) = z w
  rw [F.commute,show M.d (v w) = k.linear (z w) from DFunLike.congr_fun ev w]
  apply on_gen (f:=F.linear.comp k.linear) (g:=AddMonoidHom.id _)
  intro m x
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,e,AddMonoidHom.id_apply]

end Preserves
end HaefligerThurston.FiniteSlot
