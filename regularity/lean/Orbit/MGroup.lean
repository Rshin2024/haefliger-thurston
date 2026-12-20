import Orbit.MDefs
import Orbit.GBounds
import Orbit.GBarCycle
import FiniteCritical.ComponentStraight
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

/-!
# The detected class in ordinary discrete integral group homology

Every proposed boundary in the compactly supported group has a finite
support and hence one joint bound on the diffeomorphisms and their inverses.
-/
noncomputable section
namespace HTOrbit.M
open Equiv Metric Critical.Shift groupHomology

/-- No isotopy condition is imposed in this group. -/
def compactGroup (d : Shape) : Subgroup (D d) where
  carrier := {f | ContDiff ℝ (d.d+1 : ℕ) (f : E d → E d) ∧ ContDiff ℝ (d.d+1 : ℕ) (f.symm : E d → E d) ∧
    ∃ R : ℝ, Supported (closedBall (0 : E d) R) f}
  one_mem' := ⟨contDiff_id,contDiff_id,1,Supported.one _⟩
  mul_mem' := by
    rintro f g ⟨hf,hf',R,hR⟩ ⟨hg,hg',S,hS⟩
    refine ⟨hf.comp hg,hg'.comp hf',max R S,?_⟩
    exact (hR.mono (closedBall_subset_closedBall (le_max_left _ _))).mul
      (hS.mono (closedBall_subset_closedBall (le_max_right _ _)))
  inv_mem' := by
    rintro f ⟨hf,hf',R,hR⟩
    exact ⟨hf',hf,R,hR.inv⟩

variable {d : Shape}

theorem has_ctrl {f : D d} (h : f ∈ compactGroup d) : ∃ C, ctrl C f :=
  G.has_ctrl f h.2.2 h.1 h.2.1

theorem component_le : Critical.Component.component (E d) (d.d+1) ≤ compactGroup d := by
  intro f hf
  let g : Critical.Component.component (E d) (d.d+1) := ⟨f,hf⟩
  exact ⟨(Critical.Component.component_regular g).1,
    (Critical.Component.component_regular g).2,Critical.Component.component_support g⟩

theorem mem_compact {a : ℝ} {f : D d} (h : Critical.Small (d.d+1) 1 a f) :
    f ∈ compactGroup d :=
  ⟨h.regular,h.back,1,h.supp⟩

theorem commuting {d : Shape} {f g : D d} (h : ∀ x, f x = x ∨ g x = x) : f*g = g*f := by
  have step (a b : D d) (e : ∀ x, a x = x ∨ b x = x) (x : E d) (hx : a x = x) :
      a (b x) = b (a x) := by
    rw [hx]
    rcases e (b x) with he|he
    · exact he
    · have hb : b x = x := b.injective he
      rw [hb, hx]
  apply Equiv.ext
  intro x
  rcases h x with e|e
  · exact step f g h x e
  · exact (step g f (fun y => (h y).symm) x e).symm

/-- No finite integral combination on distinct indices is a boundary. -/
def Nonbounds {G : Type} [Mul G] {p : ℕ} (F : Branch → Fin p → G) : Prop :=
  ∀ (l : ℕ) (t : Fin l → Branch), Function.Injective t →
    ∀ (z : Fin l → ℤ) (i : Fin l), z i ≠ 0 → ∀ w : Bar G (p+1),
    (∑ a ∈ w.support, w a • bd a) ≠ ∑ j, z j • torus (F (t j))

variable {S : Subgroup (D d)}

def forgetWord (S : Subgroup (D d)) {k : ℕ} (a : Fin k → S) : Fin k → D d :=
  fun j => (a j).val

lemma forget_face {p : ℕ} (j : Fin (p+2)) (a : Fin (p+1) → S) :
    forgetWord S (face j a) = face j (forgetWord S a) := by
  funext i
  unfold forgetWord face
  split_ifs <;> rfl

lemma forget_bd {p : ℕ} (a : Fin (p+1) → S) :
    Finsupp.mapDomain (forgetWord S) (bd a) = bd (forgetWord S a) := by
  simp only [bd,Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single,forget_face]

lemma forget_torus {p : ℕ} (a : Fin p → S) :
    Finsupp.mapDomain (forgetWord S) (torus a) = torus (forgetWord S a) := by
  simp only [torus,Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_smul,
    Finsupp.mapDomain_single]
  rfl

theorem to_nonbounds (hs : S ≤ compactGroup d)
    (F : Branch → Fin d.p → S)
    (hi : Independent (d:=d) (fun b => forgetWord S (F b))) : Nonbounds F := by
  intro l t ht z i hz w he
  have hx := congrArg (Finsupp.mapDomain (forgetWord S)) he.symm
  simp only [Finsupp.mapDomain_finsetSum,Finsupp.mapDomain_smul,forget_bd,forget_torus] at hx
  obtain ⟨k,v,C,hfill⟩ := G.finite_fills (d:=d) (forgetWord S)
    (fun a j => has_ctrl (hs (a j).property)) w hx
  exact hi l t ht z i hz k v C hfill

end HTOrbit.M
