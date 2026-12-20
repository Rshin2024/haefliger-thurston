import FourierVerticalRadial
/-!
# Uniformly small joint derivatives on short radial increments
-/
noncomputable section
namespace HaefligerThurston.Fourier.Vertical
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray ThinArray.Slit Slot Slot.Boxes
variable {ι I : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ} {a : Weight I}

open FiniteSlot
variable {f g : FinPlot ι n} {X Y Z : Stage ι I}

namespace Radial

theorem slices (f : FinPlot ι n) :
    ∃ C : ℝ, 0<C ∧ ∀ s t : Tick, ∃ V : Joint ι n, Bounded V ∧
      Rapid.Size V 1 (C*|s.val-t.val|) ∧
      ∀ p : Point n, ∀ z, V (p.val,z)=travel f.val (route s p) (route t p) z-z := by
  obtain ⟨U,b,h,e⟩ := extension f
  obtain ⟨C,hc,d⟩ := shift_size b 1
  refine ⟨C,hc,fun s t => ?_⟩
  let x : Box n × Space ι := (((s.val,t.val),0),0)
  let y : Box n × Space ι := (((t.val,t.val),0),0)
  have nx : ‖x-y‖=|s.val-t.val| := by
    simp [x,y,Prod.norm_def,Real.norm_eq_abs]
  refine ⟨_,(b.translate x).pre (embedding ι n),?_,?_⟩
  · have a := d x y
    rw [nx] at a
    let v := (fun z => U (x+z))-(fun z => U (y+z))
    have hv : ContDiff ℝ ∞ v := (b.translate x).smooth.sub (b.translate y).smooth
    have m : v ∘ embedding ι n = (fun z => U (x+z)) ∘ embedding ι n := by
      funext z
      simp only [v,Function.comp_apply,Pi.sub_apply]
      have r : U (y+embedding ι n z)=0 := by
        change U ((((t.val,t.val),(0:Param n)),(0:Space ι))+(((0:ℝ × ℝ),z.1),z.2))=_
        rw [Prod.mk_add_mk,Prod.mk_add_mk,add_zero,zero_add,zero_add,h]
      rw [r,sub_zero]
    rw [←m]
    exact Gauge.pre (embedding_small ι n) hv a
  intro p z
  change U ((((s.val,t.val),(0:Param n)),(0:Space ι))+(((0:ℝ × ℝ),p.val),z))=_
  rw [Prod.mk_add_mk,Prod.mk_add_mk,add_zero,zero_add,zero_add,e]

end Radial

lemma realized [Nonempty ι] {U : Joint ι n} (k : Bounded U) (h : Rapid.Size U 1 (1/2)) :
    ∃ v : Point n→Equiv.Perm (Space ι), Valid v ∧ ∀ (p : Point n) z, v p z=U (p.val,z)+z := by
  have q := Gauge.vertical_smooth k.smooth
  have a : Rapid.Size ((Gauge.vertical U+id)-id) 1 (1/2) := by
    rw [add_sub_cancel_right];exact Gauge.vertical_size k.smooth h
  obtain ⟨f,g,_⟩ := Gauge.perturb (q.add contDiff_id) a
  change ⇑f=Gauge.vertical U+id at g
  let v := fun p : Point n => fiber g p.val
  refine ⟨v,?_,fun _ _ => rfl⟩
  have all (m : ℕ) : ∃ d, Rapid.Size U m d ∧ (m=1 → d≤1/2) := by
    by_cases e : m=1
    · subst m;exact ⟨_,h,fun _ => le_rfl⟩
    obtain ⟨d,b⟩ := k.size m
    exact ⟨_,b,fun o => (e o).elim⟩
  choose b h₀ h₁ using all
  have t : small 1 b v := by
    refine ⟨U,k.smooth,fun m => ?_,fun p z => ?_⟩
    · rw [one_mul];exact h₀ m
    · change U _=U _+z-z
      rw [add_sub_cancel_right]
  exact (Slot.valid t (fun m => (h₀ m 0).nonneg) zero_le_one (by rw [one_mul];exact h₁ _ rfl)).1


end HaefligerThurston.Fourier.Vertical
