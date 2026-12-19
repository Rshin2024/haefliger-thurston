import FourierLightMarked
/-!
# Original marked support on the selected tower, with no terms lost to cancellations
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

open Graph Localize Prefix.Phase
open scoped Diagram
variable {τ : Trace Q J} {j : J} {D : Localize.Gate ι Q.d b}


def affine (ι : Type) [Fintype ι] : Col Unit (Actual ι) →+ Graph.Chains ι :=
  (Diagram.orbit (Graph.act ι)).comp
    ((Diagram.Torus.style ι).lift.comp (Finsupp.applyAddHom ()))

omit [DecidableEq ι] [Nonempty ι] in
lemma affine_map {w : Normal (Actual ι)} {Y : Col Unit (Actual ι)}
    (e : classes (Seed.attach _ w)=classes Y) :
    affine ι Y=Diagram.orbit _ ((Diagram.Torus.style ι).lift w) := by
  have a := DFunLike.congr_fun (Diagram.start_binds e 0) ()
  rw [Diagram.start_cycle,Diagram.project_apply,Wall.Split.section_coeff,
    Finsupp.single_eq_same] at a
  exact a

omit [DecidableEq ι] [Nonempty ι] in
lemma singleton (l : List (Actual ι)) :
    affine ι (atList () l)=Diagram.orbit _ ((Diagram.Torus.style ι).lift (simplex l)) := by
  change Diagram.orbit _ ((Diagram.Torus.style ι).lift (Finsupp.single () (simplex l) ())) = _
  rw [Finsupp.single_eq_same]

variable {Y : Col Unit (Actual ι)}

lemma letter (c : Certificate τ j D) (hd : 0<Q.d)
    (v : τ.Valid (j,0) Y)
    (f : Terms (Seed.centered (compact ι) Q.d) k Y)
    (e : Terms (Seed.centered U Q.d) m Y) :
    Terms (D.good 0 0 (primaryWalls ι Q.d) Q.d) m (affine ι Y) := by
  rw [←mul_one m]
  apply active_map (Seed.centered.pure _ _) e
  intro q hq _
  obtain ⟨l,hl,h₁,h₂,e⟩ := term_at (Seed.centered.pure _ _) f hq
  have f := (recognized e).2
  have he : (l.map (torus ι).ρ).length=Q.d+1 := by rw [List.length_map,hl]
  obtain ⟨r,hr⟩ := Gauge.list_of_length he
  have a (i) : r i∈l.map (torus ι).ρ := by rw [hr];exact List.mem_ofFn.mpr ⟨i,rfl⟩
  have b (i) : r i∈q.2.val := f.symm ▸ a i
  have u := marked c (f:=r) (fun i k => v _ hq _ (b i) _ (b k))
    (fun i => centered_local hl h₁ h₂ (a i)) hd Q.d
  rw [e,singleton,hr]
  exact .single (marked_weaken u Set.Subset.rfl (D.pos _) le_rfl
    (Localize.starts (by omega)) (Localize.positive ι D.rates Q.d 0))

lemma source {w : Normal (Actual ι)}
    (c : Certificate τ j D) (hd : 0<Q.d)
    (p : Supported w Q.d) (h : (τ.seed j).start.payload=Seed.frame Y m)
    (e : classes (Seed.attach _ w)=classes Y) (a : Terms (Seed.centered U Q.d) m Y) :
    Terms (D.good 0 0 (primaryWalls ι Q.d) Q.d) m
      (Diagram.orbit _ ((Diagram.Torus.style ι).lift w)) := by
  have u : τ.frame (j,0)=Seed.frame Y m := by
    change ((τ.path j).stage 0).payload=_
    rw [(τ.path j).start,h]
  have b := τ.valid_chain (j,0)
  rw [u] at b
  obtain ⟨k,hk⟩ := p.classified a e
  rw [←affine_map e]
  exact letter c hd b hk a

end Light

end HaefligerThurston.Fourier.Tower
