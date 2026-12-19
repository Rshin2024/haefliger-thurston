import CellsLift
import CellsRound
import CellsPrism

/-! Connectivity gives homotopies of maps on bounded-dimensional CW pairs. -/
noncomputable section
namespace HaefligerThurston.Cells
open scoped unitInterval Topology
open Metric

open LoopComparison
variable {Y : Type} [TopologicalSpace Y] {y : Y} {d : ℕ}

theorem paths (h : Through y d) : Fills (endpoints (Y:=Y)) d := by
  intro j hj b a e
  have hz := h 0 (Nat.zero_le _)
  by_cases q : j = 0
  · subst j
    let := Extension.path_of_zero hz
    let t : Cell 0 := ⟨0, mem_closedBall_self zero_le_one⟩
    let p := PathConnectedSpace.somePath (b t).1 (b t).2
    refine ⟨ContinuousMap.const _ p.toContinuousMap,?_,?_⟩
    · intro z
      have he : z.val = 0 := Subsingleton.elim _ _
      have a := mem_sphere.mp z.property
      simp [he] at a
    intro u
    have eu : u = t := Subsingleton.elim _ _
    subst u
    exact Prod.ext p.source p.target
  exact endpoints_fill (fill_sphere (Nat.pos_of_ne_zero q) hz (h j hj)) b a e

open Set Topology
variable {X : Type} [TopologicalSpace X] [T2Space X]

theorem relative {D : Set X} [RelCWComplex (univ : Set X) D]
    (hd : Bound (univ : Set X) d) (h : Through y d)
    (f g : C(X,Y)) (e : EqOn f g D) : f.HomotopicRel g D := by
  let B := fun x => (f x,g x)
  have hb : ContinuousOn B (univ : Set X) :=
    (f.continuous.prodMk g.continuous).continuousOn
  let a := fun x => ContinuousMap.const I (f x)
  have ha : Extends D (endpoints (Y:=Y)) B a := by
    refine ⟨?_,fun x hx => Prod.ext rfl (e hx)⟩
    exact (show Continuous a by unfold a;fun_prop).continuousOn
  obtain ⟨w,hw,c,r⟩ := lift hd (paths h) hb ha
  have cw : Continuous w := continuousOn_univ.mp c
  refine ⟨{
    toFun := fun u => w u.2 u.1
    continuous_toFun := (cw.comp continuous_snd).eval continuous_fst
    map_zero_left := fun u => congrArg Prod.fst (r u (mem_univ _))
    map_one_left := fun u => congrArg Prod.snd (r u (mem_univ _))
    prop' := fun s x hx => ContinuousMap.congr_fun (hw hx) s }⟩

theorem homotopic [CWComplex (univ : Set X)] (hd : Bound (univ : Set X) d)
    (h : Through y d) (f g : C(X,Y)) : f.Homotopic g :=
  (relative hd h f g (fun _ hx => (Set.notMem_empty _ hx).elim)).homotopic

end HaefligerThurston.Cells
