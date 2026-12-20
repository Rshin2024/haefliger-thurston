import FullSlotEnlargement

/-!
# Slotwise splicing and masks on the full observation model
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter Assembly
open AffinePlot (Point corner)

variable {M : Model} {A : Action M} {I E B J : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Splicing (D : Full I E B J A) where
  mix : ∀ {n}, Set I → D.Entry n → D.Entry n → D.Entry n
  left : ∀ {n} {S : Set I} {i : I}, i ∈ S → ∀ x y : D.Entry n, (mix S x y).slot i = x.slot i
  right : ∀ {n} {S : Set I} {i : I}, i ∉ S → ∀ x y : D.Entry n, (mix S x y).slot i = y.slot i

namespace Splicing

variable {D : Full I E B J A} (U : Splicing D) {n m : ℕ}

def Respects (T : Test D.action) := ∀ S : Set I, ∀ {n}, ∀ x y u v : D.Entry n,
  T.same x y → T.same u v → T.same (U.mix S x u) (U.mix S y v)

lemma diagonal (S : Set I) (x : D.Entry n) : U.mix S x x = x := by
  apply Full.Entry.ext
  intro i
  by_cases h : i ∈ S
  · exact U.left h _ _
  exact U.right h _ _

lemma pull (S : Set I) (x y : D.Entry n) (v : Fin (m+1) → Point n) :
    (U.mix S x y).pull v = U.mix S (x.pull v) (y.pull v) := by
  apply Full.Entry.ext
  intro i
  change ((U.mix S x y).slot i).pull v = _
  by_cases h : i ∈ S
  · rw [U.left h,U.left h];rfl
  rw [U.right h,U.right h]
  rfl

def mask (S : Set I) : Map D.model D.model where
  f x := U.mix S x (D.model.base _)
  based _ := U.diagonal _ _
  pull x f := by
    change U.mix _ _ _ = (U.mix _ _ _).pull _
    rw [U.pull,Full.Entry.pull_base]

lemma inside {S : Set I} {i} (h : i ∈ S) (x : D.Entry n) :
    ((U.mask S).f x).slot i = x.slot i := U.left h _ _

lemma outside {S : Set I} {i} (h : i ∉ S) (x : D.Entry n) :
    ((U.mask S).f x).slot i = Plot.base := U.right h _ _

lemma empty (x : D.Entry n) : (U.mask ∅).f x = D.model.base n :=
  Full.Entry.ext (fun i => U.outside (notMem_empty i) _)

lemma full (x : D.Entry n) : (U.mask Set.univ).f x = x :=
  Full.Entry.ext (fun i => U.inside (mem_univ i) _)

lemma meet (S T : Set I) (x : D.Entry n) :
    (U.mask S).f ((U.mask T).f x) = (U.mask (S ∩ T)).f x := by
  apply Full.Entry.ext
  intro i
  by_cases hs : i ∈ S
  · rw [U.inside hs]
    by_cases ht : i ∈ T
    · rw [U.inside ht,U.inside (show i ∈ S ∩ T from ⟨hs,ht⟩)]
    rw [U.outside ht,U.outside (show i ∉ S ∩ T from fun h => ht h.2)]
  rw [U.outside hs,U.outside (show i ∉ S ∩ T from fun h => hs h.1)]

def masks : Masks D.model.complex I where
  cut S := (U.mask S).chain
  empty n z hz := by
    apply eq_of_span (f:=(U.mask ∅).linear) (g:=0) _ hz
    rintro _ ⟨x,rfl⟩
    rw [Map.linear_red,U.empty,red_base,AddMonoidHom.zero_apply]
  full n z _ := by
    apply on_gen (f:=(U.mask Set.univ).linear) (g:=AddMonoidHom.id _)
    intro k x
    rw [Map.linear_gen,U.full,AddMonoidHom.id_apply]
  meet S T n z _ := by
    apply on_gen (f:=(U.mask S).linear.comp (U.mask T).linear) (g:=(U.mask (S ∩ T)).linear)
    intro k x
    rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,Map.linear_gen,U.meet]

variable {U} {T : Test D.action}

lemma Respects.same (h : U.Respects T) (S : Set I) {x y : D.Entry n} (e : T.same x y) :
    T.same ((U.mask S).f x) ((U.mask S).f y) :=
  h _ _ _ _ _ e ((T.equiv _).refl _)

lemma Respects.active (h : U.Respects T) (S : Set I) {x y : D.Entry n}
    (e : T.active.fits x) (k : T.active.fits y) : T.active.fits (U.mix S x y) := by
  have t := h S _ _ _ _ e k
  rwa [U.diagonal] at t

lemma Respects.source (h : U.Respects T) : T.source.Respects U.masks :=
  fun S _ _ hz => T.map_source T (U.mask S) (fun _ e => h.active S e (T.active.base _)) hz

lemma Respects.target (h : U.Respects T) : T.target.Respects U.masks :=
  fun S _ _ hz => Test.maps (F:=U.mask S) (T:=T) (S:=T) (fun _ _ e => h.same S e) hz

end Splicing
end HaefligerThurston.FiniteSlot
