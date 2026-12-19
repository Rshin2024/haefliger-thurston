import WallAssembleRate
import WallFullInvariant

/-! Apply the occurrence estimate to the actual one-step contraction. -/
noncomputable section
namespace HaefligerThurston.Wall
open Finsupp HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Tuples Tuples.Tensor
variable {G I : Type} [Monoid G] {h : I → ℕ} {n m p k r v t M : ℕ}
    {X : Matrix (shape G) h} {x : Col I G}
namespace Mark
variable (a : Mark X) (u : X.Filler)

open Pool
variable {P : Price} {C : Cluster G} {L : Labels h p} {Q : Menu P}


theorem fast_contract (root : ∀ j, L.ok j a.at0) (d : (C.pool Q).rows L X.row r)
    (g : (C.pool Q).fast L X u v) :
    (C.pool Q).fast L X (a.contract u).fill (charge r v p) := by
  intro n e k x a' w
  change (C.pool Q).packet L _ (a.assemble u x)
  rw [assemble_val _ _ a']
  exact widen (Nat.add_le_add_left (charge_mono _ _ e.le) _)
    (a.partial_rate u root d g e a' w)

end Mark
end HaefligerThurston.Wall
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}

open AffinePlot.Sheets
variable {G : Type} [Monoid G] {l q : ℕ}

namespace StageData
variable (U : StageData ι H N) (π : Projection ι G) (s : Schedule ι H N) (R : Set G)

def homCost (ι : Type) [Fintype ι] [DecidableEq ι] (N p : ℕ) :=
  let a := uniformCost ι N p
  Mark.charge (rowCost a p) (fillCost a a p) p

lemma fast_real (p : ℕ) (h : H.val ≤ M) :
    ((s.actualWords π R).pool (poly M)).fast (U.labels s p) (U.actual π s.t)
      (U.actualCon π s.t).fill (homCost ι N p) := by
  have v := transfer_bound (ω:=π.evaluate s.t) (σ:=π.sectionAt H N s.t)
    (s.flow_word_graph π R) (s.log_word_graph π R)
    (U.row_bound s p h) (U.fill_bound s p h)
  exact Mark.fast_contract (U.actualMark π s.t) (U.actualFill π s.t)
    (U.base_ok s p) v.1 v.2

lemma signed_h (h : H.val ≤ M) (e : l < p) {z : U.index →₀ Normal G}
    (g : Terms (s.RawItem π R (U.labels s p) k l) m z) :
    Terms (Cluster.items (poly M) (s.actualWords π R) (U.labels s p)
      (k+homCost ι N p) (l+1))
      (m * allowance M (k+homCost ι N p)) ((U.actualCon π s.t).H z) :=
  Cluster.linear_primitive (U.fast_real π s R p h) e
    (g.relax (fun _ => s.raw_item π R M))

end StageData
end HaefligerThurston.Fourier.Center
