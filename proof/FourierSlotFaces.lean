import FourierSlotPhysical
/-!
# Ordered faces commute with finite-slot and cofinite observations after right normalization
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

open Graph Graph.Color
open ThinArray ThinArray.Slit
variable {I : Type} {N : ℕ} {K : I→Chart ι N b}
    {a : Weight I} {W : Witness a} {s : I→ℝ}
    {P Q : I→Palette ι (Set ι) (Fin (n+1))}


namespace Array

variable {C : I→Set (Space ι×Space ι)} {W' : Witness a}
    {F : I→Point n→Equiv.Perm (Space ι)} {G : I→Point m→Equiv.Perm (Space ι)}
    (X : Array W C F) (Y : Array W' C G)

theorem equality {H : I→Point n→Equiv.Perm (Space ι)} (Z : Array W' C H)
    (e : ∀ᶠ i in cofinite, X.plot i=Z.plot i) : X.label=Z.label := by
  apply Observations.Label.ext
  intro t
  apply Subtype.ext
  apply (X.based t).unique
  apply (Z.based t).congr
  filter_upwards [e] with i hi
  intro z
  rw [hi]

theorem pull (v : Fin (m+1)→Point n)
    (e : ∀ᶠ i in cofinite, ∀ t, G i t*F i (v 0)=F i (bary v t)) :
    X.label.restrict v=Y.label := by
  rw [label,Observations.Label.restrict_based,label]
  apply Observations.Label.based_eq (X.actual (fun _ => v 0))
  intro t
  apply Subtype.ext
  apply (X.describes (pullChoice v t)).unique
  apply ((Y.describes t).mul (X.describes (fun _ => v 0))).congr
  filter_upwards [e] with i hi
  intro z
  exact DFunLike.congr_fun (hi (t i)) z

theorem finite_pull (v : Fin (m+1)→Point n) (i : I)
    (e : ∀ t, G i t*F i (v 0)=F i (bary v t)) :
    (X.plot i).pull v=Y.plot i := by
  rw [plot,FiniteSlot.Plot.pull_normalize,plot]
  exact FiniteSlot.Plot.normalize_eq _ _ ⟨_,fun _ => (e _).symm⟩
end Array

namespace Reading
variable {l : I→ℝ} {v : Fin (m+1)→Fin (n+1)}
    (X : Reading W s A K P) (Y : Reading W l B K (fun i => (P i).pull v))

lemma at_face (i : I) (t : Point m) :
    expanded W Y.source i t * expanded W X.source i ((corner ∘ v) 0) =
      expanded W X.source i (bary (corner ∘ v) t) := by
  have c := (K i).cuts
  have b := (K i).depth
  have a := X.size.low i
  have u := Color.Wrapped.face (X.source i) v (Y.source i) (X.valid i)
    (Color.covers c b) (by linarith [(spaced N).small]) (by linarith [(spaced N).pos]) t
  dsimp only [expanded,Function.comp_apply]
  rw [←push_mul]
  apply congrArg
  apply Equiv.ext
  intro z
  simpa only [bary_corner,Function.comp_apply,Equiv.Perm.mul_apply] using u z

lemma faces :
    X.array.label.restrict (corner ∘ v)=Y.array.label ∧
      ∀ i, (X.array.plot i).pull (corner ∘ v)=Y.array.plot i :=
  ⟨X.array.pull Y.array _ (Eventually.of_forall (X.at_face Y)),
    fun i => X.array.finite_pull Y.array _ i (X.at_face Y i)⟩

end Reading

end HaefligerThurston.Fourier.Slot
