import PathsTrim

/-!
# Actor words on one common parameter simplex

Every selected arrow carries a compositional witness by original
arrows, in traversal order. All reparameterizations are absorbed
by the original uniform actor estimates. Each nontrivial factor
strictly consumes old height.
-/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Graph Smooth Localize
open scoped Diagram Classical

structure Manual (ι I : Type) [Fintype ι] (p : ℕ) where
  label : I → Localize.Label ι p
  height : I → ℕ
  stage : I → ℕ
  list : I → List ι

namespace Manual
variable {ι I X Y : Type} [Fintype ι] {p t : ℕ} {D : Localize.Gate ι p t}
  {B : Manual ι I p} {i j l : I} {F G : Graph.Model ι X}

def active (B : Manual ι I p) (i : I) := (B.label i).active ∧ B.height i<p

structure Leg (B : Manual ι I p) (D : Localize.Gate ι p t) (i j : I)
    (F : Graph.Model ι X) : Prop where
  active : B.active i
  target : B.active j
  drop : B.height j < B.height i
  near : Paths.Near 1 (B.stage i) (B.stage j)
  edge : (B.label i).Edge (B.label j)
  subset : B.list j ⊆ B.list i
  uses : Localize.Moves (tolerance p t) D.rates (B.label i).symmetry (D.scale (B.stage i)) F

def one (ι X : Type) [Fintype ι] : Graph.Model ι X :=
  Diagram.Family.point _ _ 1

def follow (F G : Graph.Model ι X) : Graph.Model ι X where
  vertex i := G.vertex i * F.vertex i
  value m := G.value m * F.value m
  valid i := by rw [G.valid,F.valid];rfl

lemma follow_one (F : Graph.Model ι X) : follow F (one ι X) = F := by
  apply Diagram.Family.ext
  · funext;exact one_mul _
  · funext;exact one_mul _

lemma one_follow (F : Graph.Model ι X) : follow (one ι X) F = F := by
  apply Diagram.Family.ext
  · funext;exact mul_one _
  · funext;exact mul_one _

lemma follow_assoc (F G H : Graph.Model ι X) :
    follow (follow F G) H = follow F (follow G H) := by
  apply Diagram.Family.ext
  · funext;exact (mul_assoc _ _ _).symm
  · funext;exact (mul_assoc _ _ _).symm

lemma follow_pull (F G : Graph.Model ι X) (v : Y → X) :
    (follow F G).pull v = follow (F.pull v) (G.pull v) := rfl

lemma Leg.pull (e : B.Leg D i j F) (v : Y → X) : B.Leg D i j (F.pull v) :=
  ⟨e.active,e.target,e.drop,e.near,e.edge,e.subset,by
    intro m u
    obtain ⟨g,h,l⟩ := e.uses m (v ∘ u)
    exact ⟨g,⟨h.tracks,h.vertex,h.smooth,h.small,h.forward,h.reverse,
      h.commutes,h.variation,h.normalized⟩,l⟩⟩

inductive Route (B : Manual ι I p) (D : Localize.Gate ι p t) :
    I → I → Graph.Model ι X → Prop
  | unit (i : I) : Route B D i i (one ι X)
  | next {i j l : I} {F G : Graph.Model ι X} : B.Leg D i j F → Route B D j l G →
      Route B D i l (follow F G)

lemma Leg.route (e : B.Leg D i j F) : B.Route D i j F := by
  have b := Route.next e (Route.unit j)
  rwa [follow_one] at b

namespace Route

lemma pull (e : B.Route D i j F) (v : Y → X) : B.Route D i j (F.pull v) := by
  induction e with
  | unit => exact .unit _
  | next l _ ih => exact .next (l.pull v) ih

lemma compose (a : B.Route D i j F) (b : B.Route D j l G) : B.Route D i l (follow F G) := by
  induction a with
  | unit => rw [one_follow];exact b
  | next w _ ih => rw [follow_assoc];exact .next w (ih b)

lemma join {G : Graph.Model ι Y} (a : B.Route D i j F) (b : B.Route D j l G) :
    B.Route D i l (G.join F) :=
  (a.pull Prod.snd).compose (b.pull Prod.fst)

lemma le (a : B.Route D i j F) : B.height j ≤ B.height i := by
  induction a with
  | unit => exact le_rfl
  | next e _ ih => exact ih.trans e.drop.le

lemma charge (a : B.Route D i j F) : B.height i - B.height j ≤ p := by
  cases a with
  | unit => omega
  | next e _ => exact (Nat.sub_le _ _).trans e.active.2.le

lemma hide (a : B.Route D i j F) : B.list j ⊆ B.list i := by
  induction a with
  | unit => exact List.Subset.refl _
  | next e _ ih => exact fun _ q => e.subset (ih q)

lemma edge (a : B.Route D i j F) : (B.label i).Edge (B.label j) := by
  induction a with
  | unit => exact Label.identity _
  | next e _ ih =>
    exact ⟨fun U b => ih.sym _ (e.edge.sym _ b),ih.smaller.trans e.edge.smaller,
      ih.included.trans e.edge.included,fun x h =>
        (ih.fixed x (fun g => h (e.edge.smaller g))).trans (e.edge.fixed x h)⟩

lemma range (a : B.Route D i j F) :
    Paths.Near (B.height i-B.height j) (B.stage i) (B.stage j) := by
  induction a with
  | unit => exact Near.self _ _
  | next e r ih =>
    have h := r.le
    have u := e.drop
    exact (e.near.join ih).widen (by omega)

end Route
end Manual
end HaefligerThurston.Paths
