import PathsThinPull

/-! Reinstating a finite initial segment and reducing vanishing on arbitrary
weighted families to vanishing on natural-number indexed families. -/

noncomputable section
namespace HaefligerThurston.Paths.Array
open ThinArray AffinePlot Filter Set
open Placement.Linear Placement.Linear.Model
open scoped Classical

variable {I J D P : Type} {a : Weight I} {b : Weight J} {n p : ℕ}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem of_nat (a : Weight I)
    (h : ∀ b : Weight ℕ, Subsingleton ((family b D P).complex.H n)) :
    Subsingleton ((family a D P).complex.H n) := by
  obtain ⟨b,f,e⟩ := numbering a
  let _ := h b
  exact Function.Injective.subsingleton
    (Function.LeftInverse.injective (g:=(pullback f e D P).chain.map n)
      (f:=(f.simultaneous D P).chain.map n) (retract_class f e))

theorem lower_of_nat (a : Weight I)
    (h : ∀ b : Weight ℕ, Lower b D P n) : Lower a D P n := by
  rintro (_|k) hp hl
  · exact False.elim (Nat.lt_irrefl _ hp)
  apply (family_iff a D P k).mpr
  exact of_nat a (fun b => (family_iff b D P k).mp (h b _ hp hl))

variable {a : Weight ℕ}

lemma outside (a : Weight ℕ) (N : ℕ) : (range (includeTail a N).slot)ᶜ.Finite := by
  apply (finite_Iic N).subset
  intro j hj
  change j≤N
  by_contra e
  exact hj ⟨j-N,Nat.sub_add_cancel (le_of_not_ge e)⟩

lemma recover (low : Lower a D P (p+1))
    (ho : Subsingleton ((ordinary (D × P)).complex.H (p+1)))
    (z : (family a D P).complex.cycles (p+1)) (N : ℕ)
    (e : (restrict a D P N).linear z.val ∈ (family (tail a N) D P).complex.bounds (p+1)) :
    z.val ∈ (family a D P).complex.bounds (p+1) := by
  apply retain_complement low ((ordinary_iff _ _).mpr ho) (outside a N) z.property
  rw [compl_compl,←image (includeTail a N) (fun _ => rfl)]
  exact ((includeTail a N).simultaneous D P).chain.onBounds _ e

lemma kill (low : Lower a D P (p+1))
    (ho : Subsingleton ((ordinary (D × P)).complex.H (p+1)))
    (z : (family a D P).complex.cycles (p+1)) (N : ℕ)
    (e : (restrict a D P N).chain.map (p+1) ((family a D P).complex.cls (p+1) z)=0) :
    (family a D P).complex.cls (p+1) z=0 := by
  apply ((family a D P).complex.cls_zero _ _).mpr
  rw [Assembly.ChainMap.map_cls] at e
  exact recover low ho z N (((family (tail a N) D P).complex.cls_zero _ _).mp e)

lemma tails (low : Lower a D P (p+1))
    (ho : Subsingleton ((ordinary (D × P)).complex.H (p+1)))
    (h : ∀ z : (family a D P).complex.cycles (p+1),
      ∃ N, (restrict a D P N).chain.map (p+1) ((family a D P).complex.cls (p+1) z)=0) :
    Subsingleton ((family a D P).complex.H (p+1)) := by
  apply ((family a D P).complex.vanishes _).mpr
  intro x hx
  let z : (family a D P).complex.cycles (p+1) := ⟨x,hx⟩
  obtain ⟨N,e⟩ := h z
  exact ((family a D P).complex.cls_zero _ z).mp (kill low ho z N e)

theorem families (a : Weight I) (low : ∀ b : Weight ℕ, Lower b D P (p+1))
    (ho : Subsingleton ((ordinary (D × P)).complex.H (p+1)))
    (h : ∀ (b : Weight ℕ) (z : (family b D P).complex.cycles (p+1)),
      ∃ N, (restrict b D P N).chain.map (p+1) ((family b D P).complex.cls (p+1) z)=0) :
    Subsingleton ((family a D P).complex.H (p+1)) :=
  of_nat a (fun b => tails (low b) ho (h b))

end HaefligerThurston.Paths.Array
