import DevelopmentShuffle

/-! Test-by-test argument for signed arrays. Each test can have
a different pairing of terms. -/
noncomputable section
namespace HaefligerThurston.Development.Shift
open Smooth Fourier AffinePlot
open Refinement Refinement.Tuples
open Fourier.Vertical
open scoped Classical Diagram
open Placement.Linear.Model
open Development.Finite (space)
variable {ι I J : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {X Y : Stage ι I} {Z : Stage ι J} {n m r : ℕ}
    {a : ThinArray.Weight I} (u : Actor a X Y r)

open HaefligerThurston.Vertical

lemma maps_ker (A : FiniteSlot.Test (X.full a).action) (B : FiniteSlot.Test (Y.full a).action)
    (e : ∀ (x y : X.Entry a n), A.same x y → ∀ v : path r n (r+n),
      B.same (act u x v) (act u y v)) {z : X.chains a} (h : z ∈ A.ker n) :
    combined u z ∈ B.ker (r+n) := by
  apply map_of_span _ h
  rintro _ ⟨x,y,g,rfl⟩
  rw [map_sub,combined_gen,combined_gen,difference]
  apply Placement.Linear.draw_span _ _ (steps_mem r n)
  intro v
  change signed u x v - signed u y v ∈ B.ker (r+n)
  unfold signed
  rw [←map_sub]
  exact Vertical.norm.kernel B (FiniteSlot.pair_gen (R:=B.same) (e x y g v))

lemma preserves {z : X.chains a} (h : z ∈ Vertical.selected (X.full a).tests n) :
    combined u z ∈ Vertical.selected (Y.full a).tests (r+n) := by
  obtain ⟨k,l⟩ := (mem_selected _).mp h
  exact (mem_selected _).mpr
    ⟨maps_ker u _ _ (fun _ _ e _ => u.compact e _ _) k,
     fun j => maps_ker u _ _ (fun _ _ e _ => u.selected j e _ _) (l (u.link.flag j))⟩

lemma normalized (z : X.chains a) :
    project (Y.modelOf a) (combined u z) = combined u z := by
  apply on_gen (f:=(project (Y.modelOf a)).comp (combined u))
  intro n x
  rw [AddMonoidHom.comp_apply,combined_gen,input,Placement.Linear.draw_target]
  simp only [signed,idem]

theorem maps {z : X.chains a} (h : z ∈ Vertical.selected (X.full a).tests n) :
    combined u z ∈ (Vertical.normalized (Y.full a).tests).fit (r+n) :=
  normalized_iff.mpr ⟨preserves u h,normalized u z⟩

end HaefligerThurston.Development.Shift
