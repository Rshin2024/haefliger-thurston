import WallSwitch

/-! Integral subgroups specified by an arbitrary set of commuting
translations, in each degree of the same matrix. -/
noncomputable section
namespace HaefligerThurston.Fourier.Center
open Smooth Prefix Prefix.Graded Prefix.Torus Wall Wall.Tuples
open HaefligerThurston.Refinement.Tuples
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Radius} {n m N p r k M : ℕ}

open AffinePlot.Sheets
variable {G : Type} [Monoid G] {l q : ℕ}


namespace StageData
variable (U : StageData ι H N) (π : Projection ι G)

def regularItem (S : Set (Space ι)) (n : ℕ) (x : U.index →₀ Normal G) :=
  ∃ (i : U.index) (v : List G), Supports S (U.assigned i) ∧
    U.height i+v.length=n+1 ∧ (∀ g ∈ v, g ∈ WSym π S) ∧
    x = Finsupp.single i (simplex v)

def restricted (S : Set (Space ι)) (n : ℕ) : AddSubgroup (U.index →₀ Normal G) :=
  AddSubgroup.closure {x | U.regularItem π S n x}

lemma restrict_output (s : Schedule ι H N) {z : U.index →₀ Normal G}
    (u : Cluster.items (poly M) (s.actual π) (U.labels s p) k n z) :
    z ∈ U.restricted π s.sym n := by
  obtain ⟨⟨i,_,b,⟨W,j,h,_,v,e,x,rfl⟩,rfl⟩,a⟩ := u
  have r := slicer_id a
  rw [slicer,diag_single,slice_simplex] at r
  split at r
  · rename_i g
    exact AddSubgroup.subset_closure ⟨i,v,((U.active s p k i).mp b).2,g,
      fun w y => witness_sym s π h (x w y),rfl⟩
  · rw [←r,Finsupp.single_zero];exact AddSubgroup.zero_mem _

end StageData

lemma restrict_input (s : Schedule ι H N) (π : Projection ι G)
    (a : ¬s.Live 0) (e : n < p) {z : (formalResolution ι H N).index →₀ Normal G}
    (w : (formalResolution ι H N).regularItem π s.sym n z) :
    ∃ k, Terms (Cluster.items (poly M) (s.actual π) ((formalResolution ι H N).labels s p) k n) 1 z := by
  obtain ⟨i,v,b,d,u,rfl⟩ := w
  cases v with
  | nil => rw [simplex_nil,Finsupp.single_zero];exact ⟨0,Terms.empty⟩
  | cons g v =>
    rw [List.length_cons] at d
    have f := gen_degree g v
    let S : Set G := {x | x ∈ g::v}
    refine ⟨v.length,Terms.single ⟨⟨i,_,(labels_all s a _ _ _).mpr ⟨by omega,b⟩,
      ⟨S,v.length,witness_off s π a (fun {_} h => u _ h) _,Nat.lt_two_pow_self.le,
        g::v,rfl,fun _ t => t,rfl⟩,rfl⟩,?_⟩⟩
    exact single_degree _ _ (by omega) f

end HaefligerThurston.Fourier.Center
