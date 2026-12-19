import FourierLightCertificate
import AffinePlotPeriodicAffine
/-!
# Actual support of surviving entries depends only on the placed bar class
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower
open Filter Real Smooth AffinePlot.Sheets Prefix Prefix.Graded Prefix.Torus
open scoped Classical Topology ContDiff
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {t : Bootstrap.Parameters} {Q : Round.Plan ι t}
    {i r n k K : ℕ} {g : Lifts ι} {ε d : ℝ}

namespace Light
open AffinePlot AffinePlot.Stairs
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {A W T : ℝ} {p m b N : ℕ}


variable {Z : Prefix.Phase.Frame ι} {v : Pass.Solution Z}
    {x : Chain (Space ι) (p+1)}


open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Paired Wall.Tuples.Tensor
open Coords
variable {G : Type} [Group G] {z y : Col I G}


def compact (ι : Type) [Fintype ι] := Set.range (AffinePlot.Sheets.extend (ι:=ι))

def Supported (x : Normal (Actual ι)) (n : ℕ) :=
  ∃ m y, Terms (Seed.simplex (compact ι) n) m y ∧
    (Tuples.translations _).q y=(Tuples.translations _).q x

omit [DecidableEq ι] [Nonempty ι] in
lemma supported_of_terms {w : Normal (Actual ι)} (e : U⊆compact ι)
    (h : Terms (Seed.simplex U n) m w) : Supported w n := by
  refine ⟨m,w,h.relax ?_,rfl⟩
  rintro _ ⟨l,g,f,rfl⟩
  exact ⟨l,g,fun _ a _ b => e (f _ a _ b),rfl⟩

omit [DecidableEq ι] [Nonempty ι] in
lemma realized_support {z : Bar (Actual ι)}
    (h : Built (bar (n:=n)) (Placed (inclusion ι) r (exp (-A*T))) m z) :
    ∃ y, Terms (Seed.simplex (compact ι) n) m y ∧ (Tuples.translations _).q y=z := by
  induction h with
  | zero => exact ⟨0,.zero,map_zero _⟩
  | @atom u h =>
    obtain ⟨w,_,rfl⟩ := h
    let a := AffinePlot.Sheets.extend ∘ w
    refine ⟨_,.single ⟨List.ofFn a,List.length_ofFn,?_,rfl⟩,?_⟩
    · intro f hf g hg
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hg
      exact ⟨w i*(w j)⁻¹,by rw [map_mul,map_inv];rfl⟩
    · rw [List.map_ofFn];rfl
  | neg _ ih =>
    obtain ⟨x,u,v⟩ := ih
    exact ⟨_,.neg u,by rw [map_neg,v]⟩
  | add _ _ ih ik =>
    obtain ⟨x,u,v⟩ := ih
    obtain ⟨y,t,b⟩ := ik
    exact ⟨_,.add u t,by rw [map_add,v,b]⟩
  | le _ h ih =>
    obtain ⟨x,u,v⟩ := ih
    exact ⟨_,.enlarge u h,v⟩

omit [DecidableEq ι] [Nonempty ι] in
lemma Origin.support (a : Origin x r A W T) : Supported a.x (p+1) := by
  obtain ⟨m,_,h⟩ := a.placed.count
  exact ⟨m,realized_support h⟩

omit [DecidableEq ι] [Nonempty ι] in
lemma Supported.classified {x : Normal (Actual ι)} {y : Col Unit (Actual ι)}
    (h : Supported x n) (f : Terms (Seed.centered U n) m y)
    (v : classes (Seed.attach _ x)=classes y) :
    ∃ k, Terms (Seed.centered (compact ι) n) k y := by
  obtain ⟨k,w,hw,he⟩ := h
  obtain ⟨z,hz,hc⟩ := Seed.normalize hw
  have e : classes (Seed.attach _ w)=classes (Seed.attach _ x) := by
    have r := (Seed.right (Actual ι)).preserves_zero (show
      (Tuples.translations _).q (w-x) = 0 by rw [map_sub,he,sub_self])
    change classes (Seed.attach _ (w-x))=0 at r
    rwa [map_sub,map_sub,sub_eq_zero] at r
  have a := unique hz f (hc.symm.trans (e.trans v))
  exact ⟨k,a ▸ hz⟩

end Light

end HaefligerThurston.Fourier.Tower
