import TransportCore.WallImage

/-! Chain contraction of the inclusion cone for a product projection.
Use the cone convention (v,w) ↦ (dv+w,−dw) of the one-step argument. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


namespace Projector
variable (F : Projector X)

def correct (k : ℕ) := (F.adjust k).comp ((AddMonoidHom.id _) - F.p)

lemma correct_eq (k : ℕ) (z : Normal X) :
    F.correct k z = F.adjust k (z - F.p z) := rfl

lemma correct_boundary {z : Normal X} (h : z ∈ level X n) :
    d _ (F.correct (n+1) z) + F.correct n (d X z) = z - F.p z := by
  rw [correct_eq,correct_eq,←F.chain,←map_sub]
  exact (F.homotopy ((level X n).sub_mem h (F.deg h))).trans
    (by rw [map_sub,F.square,sub_self,sub_zero])

lemma correct_fixed {z : Normal X} (h : z ∈ F.fixed) : F.correct k z = 0 := by
  rw [correct_eq,fixed_iff.mp h,sub_self,map_zero]

def coneD (X : Type) (x : Normal X × Normal X) :=
  (d _ x.1 + x.2, -d _ x.2)

def coneH (k : ℕ) (x : Normal X × Normal X) := (F.correct k x.1,F.p x.1)

theorem cone_homotopy {x : Normal X × Normal X} (h : x.1 ∈ level X n) (a : x.2 ∈ F.fixed) :
    coneD X (F.coneH (n+1) x) + F.coneH n (coneD X x) = x := by
  obtain ⟨z,w⟩ := x
  change z ∈ level X n at h
  change w ∈ F.fixed at a
  apply Prod.ext
  · change d _ (F.correct (n+1) z) + F.p z + F.correct n (d _ z + w) = z
    rw [map_add, F.correct_fixed a, add_zero,add_right_comm,F.correct_boundary h,sub_add_cancel]
  · change -d _ (F.p z)+F.p (d _ z+w) = w
    rw [F.chain,map_add,fixed_iff.mp a,neg_add_cancel_left]

variable {F} {S : Set X}
theorem Controlled.cone (h : F.Controlled S m)
    {z : Normal X} (v : Limited S n k z) (w : Normal X) :
    Limited S (n+1) ((k+k*m^n)*(constant n*(m+1)^n)) (F.coneH (n+1) (z,w)).1 ∧
      Limited S n (k*m^n) (F.coneH (n+1) (z,w)).2 ∧
      (F.coneH (n+1) (z,w)).2 ∈ F.fixed :=
  ⟨h.adjust (v.sub (h.many v)),h.many v,F.fixed_map _⟩

end Projector
end FiniteOrderTools.Refinement.Tuples
