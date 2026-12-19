import DiagramLiftLink

/-! No kernel corrections on genuine affine sections. -/
noncomputable section
namespace HaefligerThurston.Diagram
open Wall Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
variable {G I J A : Type} [Group G] [Monoid A] {π : G →* A}
    {h : I → ℕ} {l : J → ℕ} {n : ℕ} {s : Style π}
    {U : Matrix (Wall.Tuples.shape G) h} {V : Matrix (Wall.Tuples.shape G) l}
    {x : Col I G} {y z : Col J G}

lemma Style.repeated (s : Style π) (x : Normal G) : s.H (s.lift x) = 0 := by
  have e : s.path s.simplexFamily = s.simplexFamily.pull (@Prod.snd Bool G) := by
    apply Family.ext
    · rfl
    · funext t
      exact s.fixed _ _
  rw [Style.lift,Style.H_draw,e,draw_pull]
  let f : Bool → Bool := fun _ => false
  have g : induced f Style.interval = 0 := by
    rw [Style.interval,induced_simplex]
    exact simplex_degenerate (.repeated ..)
  have a := pair_natural f (id : G → G) Style.interval x
  rw [g,map_zero,AddMonoidHom.zero_apply] at a
  have b := congrArg (induced (@Prod.snd Bool G)) a.symm
  rw [induced_comp,map_zero] at b
  exact (congrArg (draw s.simplexFamily) b).trans (map_zero _)

lemma Style.vertical_section (s : Style π) (h : I → ℕ) (x : Col I G) :
    s.split.vertical h (s.split.sectionOp x) = 0 := by
  ext i
  rw [Split.vertical_coeff,Split.section_coeff]
  change sign _ _ (s.H (s.lift _)) = 0
  rw [s.repeated,map_zero]

lemma stays {X : Matrix (shape π) h} {v : I →₀ Chains π}
    (e : X.d v = 0) (f : s.split.vertical h v = 0) (k : ℕ) :
    (s.split.sweep X).step k v = v ∧ (s.split.sweep X).walk k v = 0 := by
  induction k with
  | zero => exact ⟨rfl,rfl⟩
  | succ k ih =>
    rw [Retreat.step_succ,Retreat.walk_succ,ih.1,ih.2,Split.sweep_val,e,f,map_zero,
      map_zero,sub_zero,sub_zero,zero_add]
    exact ⟨rfl,f⟩

lemma liftZ_exact (a : (liftModule s U).d (s.split.sectionOp x) = s.split.sectionOp (U.d x))
    (n : ℕ) : liftZ s U n x = s.split.sectionOp x := by
  have e := (liftModule s U).square (s.split.sectionOp x)
  rw [a] at e
  rw [liftZ,Split.liftCycle,a,(stays e (s.vertical_section _ _) (n+1)).2,sub_zero]

lemma arrow_zero (s : Style π) (F : Arrow U V) {i : I} (a : h i = 0) :
    (liftMap s F).row i = s.split.sectionOp (F.row i) := by
  change s.split.growing F (h i+1) i = _
  rw [Split.growth,ite_eq_left rfl,Split.repairArrow,Split.discrepancy_zero _ _ _ a,
    map_zero,sub_zero]

end HaefligerThurston.Diagram
