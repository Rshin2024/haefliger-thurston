import FiniteDirect.RelationsPlot
import FiniteDirect.RelationsSphere
import FiniteDirect.RelationsPolyNatural
import FiniteDirect.RelationsPolySmooth

/-! Transfer on a finite collection of singular simplices and their faces. -/
noncomputable section
namespace FiniteDirect.Recovery.Relations.Poly
open FiniteOrderTools Hur Hur.SphereGlue FiniteGerms FiniteTransport FiniteTransport.Box
open Finsupp
open scoped Topology ContDiff

variable {A ι Y : Type} [Fintype A] [Fintype ι] [TopologicalSpace Y]
    {n j k q : ℕ}
    (g : A → C(Δ q,Y)) (B : Board (Tests A q) ι k)

def Inside (f : C(Δ j,Y)) : Prop :=
  ∀ x : Δ j, start k (marks g f x.val) ∈ B.carrier

theorem start_smooth (f : C(Δ j,Y)) :
    ContDiff ℝ ∞ (fun x => start (ι:=ι) k (marks g f x)) :=
  (marks_smooth g f).prodMk contDiff_const

def basePlot (f : C(Δ j,Y)) (h : Inside g B f) : C(Δ j,X B) :=
  ⟨fun x => ⟨_,h x⟩, ((start_smooth g (k:=k) (ι:=ι) f).continuous.comp
    continuous_subtype_val).subtype_mk _⟩

variable [FiniteDirect.Regularity] {u : Family ι n k}
    {B : Board (Tests A q) ι k} (P : Assign B u)

theorem plot_smooth (f : C(Δ j,Y)) (h : Inside g B f) : Smooth (basePlot g B f h) :=
  ⟨_, (start_smooth g (k:=k) (ι:=ι) f).of_le (by simp),fun _ => rfl⟩

open Classical in
def site (f : C(Δ j,Y)) : Cell n j :=
  if h : Inside g B f then P.app (basePlot g B f h) (plot_smooth g f h)
  else Box.zero (center n) j

lemma site_inside {f : C(Δ j,Y)} (h : Inside g B f) :
    site g P f = P.app (basePlot g B f h) (plot_smooth g f h) := by
  rw [site,dite_eq_left h]

theorem site_eq (f : C(Δ j,Y)) (p : C(Δ j,X B)) (hp : Smooth p)
    (he : ∀ x, coord (p x) = start k (marks g f x.val)) :
    P.app p hp = site g P f := by
  have h : Inside g B f := fun x => (he x) ▸ (show coord (p x) ∈ B.carrier from (p x).property)
  have eq : p = basePlot g B f h := ContinuousMap.ext fun x => Subtype.ext (he x)
  subst p
  exact (site_inside g P h).symm

lemma site_face (f : C(Δ (j+1),Y)) (h : Inside g B f) (i : Fin (j+2)) :
    Box.pull i.succAbove (site g P f) = site g P ((Above.sing Y).face i f) := by
  have he (x : Δ j) :
      marks g f (stdSimplex.map i.succAbove x).val =
        marks g ((Above.sing Y).face i f) x.val :=
    marks_map g f (Fin.succAboveOrderEmb i) x
  have hi : Inside g B ((Above.sing Y).face i f) := by
    intro x
    rw [← he]
    exact h _
  rw [site_inside g P h,site_inside g P hi]
  apply P.natural
  intro x
  exact Subtype.ext (congrArg (start (ι:=ι) k) (he x).symm)

def push (j : ℕ) : (Above.sing Y).Ch j →ₗ[ℤ] (obj (center n)).Ch j :=
  linearCombination ℤ (fun f => (obj (center n)).gen (site g P f))

theorem push_gen (f : C(Δ j,Y)) :
    push g P j ((Above.sing Y).gen f) = (obj (center n)).gen (site g P f) := by
  erw [push,Strip.Obj.gen,linearCombination_single,one_smul]

theorem push_d_gen (f : C(Δ (j+1),Y)) (h : Inside g B f) :
    (obj (center n)).d j (push g P (j+1) ((Above.sing Y).gen f)) =
      push g P j ((Above.sing Y).d j ((Above.sing Y).gen f)) := by
  erw [push_gen,Strip.Obj.d_gen,Strip.Obj.d_gen,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  erw [map_zsmul,push_gen]
  exact congrArg (fun v : Cell n j => (-1:ℤ)^i.val • (obj (center n)).gen v)
    (site_face g P f h i)

theorem push_d (w : (Above.sing Y).Ch (j+1)) (h : ∀ f ∈ w.support, Inside g B f) :
    (obj (center n)).d j (push g P (j+1) w) =
      push g P j ((Above.sing Y).d j w) :=
  Strip.Obj.on_support (((obj (center n)).d j).comp (push g P (j+1)))
    ((push g P j).comp ((Above.sing Y).d j)) w (fun f hf => push_d_gen g P f (h f hf))

theorem push_fundamental (f : C(Edge k,Y)) :
    push g P k (fundamental f) = shell (fun i => site g P (facet f i)) := by
  rw [fundamental,map_sum,shell]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_zsmul,push_gen]

end FiniteDirect.Recovery.Relations.Poly
