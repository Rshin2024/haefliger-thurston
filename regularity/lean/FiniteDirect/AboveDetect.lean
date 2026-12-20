import FiniteDirect.AboveSign

/-!
# Detection on the fundamental cycle of a simplex boundary

Killing that cycle against every integral abelian cocycle suffices.
There is no assumption that the target is itself a loop space.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Hur Prism SphereGlue
open scoped Topology unitInterval
variable {k : ℕ} {Y : Type} [TopologicalSpace Y] {y : Y}

def facet (i : Fin (k+2)) : C(S k,SphereGlue.Edge k) :=
  ⟨fun t => ⟨insert i t,i,insert_zero _ _⟩,(insert i).continuous.subtype_mk _⟩

def Cocycle {A : Type} [AddCommGroup A] (w : C(S k,Y) → A) : Prop :=
  ∀ f : C(S (k+1),Y), ∑ i : Fin (k+2), (-1:ℤ)^i.val • w (face i f) = 0

def Invisible (f : C(SphereGlue.Edge k,Y)) : Prop :=
  ∀ {A : Type} [AddCommGroup A] (w : C(S k,Y) → A), Cocycle w →
    ∑ i : Fin (k+2), (-1:ℤ)^i.val • w (f.comp (facet i)) = 0

variable {d : D Y k}

def reading (hd : Neat d y) (f : C(S k,Y)) : GroupAt k y :=
  cls ⟨lastMap d f,hd.based f⟩

lemma reading_based (hd : Neat d y) {f : C(S k,Y)} (hf : Based y f) :
    reading hd f = cls ⟨f,hf⟩ := by
  symm
  exact cls_eq.mpr ⟨d f,hd.starts f,fun _ => rfl,hd.keeps _ hf⟩

lemma reading_cocycle [NeZero k] [Nontrivial (Fin k)] (hd : Neat d y) :
    Cocycle (reading hd) := by
  intro f
  obtain ⟨g,hg⟩ := compatible_top hd f
  exact zero_boundary (fun i => ⟨_,hd.based (face i f)⟩) g hg

theorem detect (hk : 2 ≤ k) (low : ∀ i < k, Subsingleton (π_ i Y y))
    (h : ∀ f : C(SphereGlue.Edge k,Y), Invisible f) : Subsingleton (π_ k Y y) := by
  let : NeZero k := ⟨by omega⟩
  let : Nontrivial (Fin k) :=
    ⟨⟨⟨0,by omega⟩,⟨1,by omega⟩,fun e => Nat.zero_ne_one (congrArg Fin.val e)⟩⟩
  obtain ⟨d,hd⟩ := neat (fun i hi => compress_of_subsingleton (low i hi))
  have hc : reading hd (ContinuousMap.const _ y) = 0 := by
    rw [reading_based hd (fun _ _ => rfl)]
    rfl
  apply subsingleton_of_compress
  intro f hf
  let a : Fin (k+2) → C(S k,Y) := fun i => if i = 0 then f else ContinuousMap.const _ y
  have ha (i) : Based y (a i) := by
    by_cases e : i = 0
    · simpa [a,e] using hf
    exact fun _ _ => by simp [a,e]
  have e (i : Fin (k+2)) : (glue ha).comp (facet i) = a i :=
    ContinuousMap.ext fun z => SphereGlue.eval ha i z
  have hv := h (glue ha) (reading hd) (reading_cocycle hd)
  simp only [e] at hv
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_univ _) (fun i _ hi => by simp [a,hi,hc])] at hv
  have hr : reading hd f = 0 := by simpa [a] using hv
  rw [reading_based hd hf] at hr
  exact cls_eq (a:=⟨f,hf⟩) (b:=blank k y) |>.mp hr

end FiniteOrderTools.FiniteGerms.Above
