import FourierGraphColorObserve
/-!
# Strict deck changes and restrictions of the actual Euclidean lists
-/
noncomputable section
namespace HaefligerThurston.Fourier.Graph
open HaefligerThurston.Smooth AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff

variable {ι : Type} [Fintype ι]

open AffinePlot Rapid
variable {X Y : Type} {n m k j r : ℕ} {d c ε : ℝ} {A B C : ℕ→ℝ}
  {p : Point n→Actual ι} {g : Point n→Lifts ι}
  {γ : Point m→Ω ι→Point n}

namespace Color
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Diagram.Grid
open scoped Diagram Classical
variable {κ κ' : Type} {E V W : Set (Ω ι)}

variable {z : Cycle ι κ} {F H : Palette ι κ (Fin (n+1))}

namespace Source
variable {r : ℕ}

variable {s : Cycle ι (Set ι)} (a b c : ι→ℝ)

def crop (V : Set (Space ι)) (v : Sample ι (Space ι)) : Sample ι V :=
  ⟨v.1,fun t x => v.2 t x⟩

def translate (v : Sample ι (Space ι)) : Sample ι (Space ι) :=
  ⟨v.1,fun t x => x + (v.2 t (Sheet.change b a x) - Sheet.change b a x)⟩

lemma trans_eq (v : Sample ι (Space ι)) :
    translate b c (translate a b v) = translate a c v := by
  rcases v with ⟨n,F⟩
  unfold translate
  congr 1
  funext t x
  simp only [Sheet.composite]
  abel

lemma trans_self (v : Sample ι (Space ι)) : translate a a v=v := by
  rcases v with ⟨n,F⟩
  unfold translate
  congr 1
  funext t x
  rw [Sheet.identity];abel

def apply (a : ι→ℝ) :=
  sampleAt (id : Space ι→Space ι) (fun x => Sheet.color (Sheet.index a x))

lemma trans_apply (v : Source ι (Set ι)) : translate a b (apply a v)=apply b v := by
  unfold translate apply sampleAt
  congr 1
  funext t x
  exact (Sheet.changed_displacement x t Sheet.color (plots v.2)).symm

lemma change_natural {Z : Type} (f : Sample ι (Space ι)→Z) (g : Source ι (Set ι)→Z)
    (u : ∀ v, f (apply a v)=g v) :
    FreeAbelianGroup.map f (physical a s) = FreeAbelianGroup.map g (unpack ι (Set ι) s) := by
  change FreeAbelianGroup.map f (FreeAbelianGroup.map (apply a) _) = _
  induction unpack ι (Set ι) s using FreeAbelianGroup.induction_on with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | of v => exact congrArg FreeAbelianGroup.of (u v)

theorem physical_change (s : Cycle ι (Set ι)) :
    FreeAbelianGroup.map (translate a b) (physical a s) = physical b s :=
  change_natural a _ _ (trans_apply a b)

theorem physical_region (s : Cycle ι (Set ι)) (V : Set (Space ι)) :
    FreeAbelianGroup.map (crop V) (physical a s) = region a V s :=
  change_natural a _ _ (fun _ => rfl)

theorem physical_zero (h : s∈genuine (base ι (Set ι))) (i : ι)
    (e : (Diagram.retainColors (act ι) (Subtype.val : Sheet.retained i→Set ι)).pass s=0) :
    FreeAbelianGroup.map (crop {x | Sheet.inside a i x}) (physical a s)=0 :=
  (physical_region _ _ _).trans (on_strip h _ _ e)

theorem physical_outside (h : s∈genuine (base ι (Set ι))) (ha : ∀ i, a i∈Set.Ioc (-1:ℝ) 0)
    (e : (Diagram.retainColors (act ι) (Subtype.val : other ι→Set ι)).pass s=0) :
    FreeAbelianGroup.map (crop {x : Space ι | (Fintype.card ι:ℝ)<‖x‖}) (physical a s)=0 :=
  (physical_region _ _ _).trans (outside h ha e)

end Source
end Color

end HaefligerThurston.Fourier.Graph
