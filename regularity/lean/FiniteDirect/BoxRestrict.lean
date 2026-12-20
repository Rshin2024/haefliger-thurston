import FiniteDirect.Order
import FiniteDirect.BoxObject

/-! Restricting the spatial region without changing the parameter simplex. -/
noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteTransport.Box
open Plaque Filter
open scoped Topology ContDiff

variable {n k m j : ℕ} {R S : Region n} {T U W : Data n k}

open FiniteOrderTools Strip

omit [FiniteDirect.Regularity] in
theorem pull_vanishing {X Y : Obj} {N : ℕ} (f : Strip.Map X Y)
    (hb : ∀ j, Function.Bijective (f.app (k:=j))) (h : Acyclic Y N) : Acyclic X N := by
  let e (j : ℕ) : X.simplex j ≃ Y.simplex j := Equiv.ofBijective _ (hb j)
  have he (j : ℕ) (z : Y.simplex j) : f.app ((e j).symm z) = z := (e j).apply_symm_apply z
  let g : Strip.Map Y X :=
    { app := fun {j} z => (e j).symm z
      natural := fun v z => by
        apply (hb _).injective
        rw [he,f.natural,he] }
  exact h.retract f g fun j z => (e j).symm_apply_apply z

structure Sub (S R : Region n) : Prop where
  domain : S.K ⊆ R.K
  fixed : S.B ⊆ R.B

lemma Valid.sub (v : Valid R T) (h : Sub S R) : Valid S T :=
  ⟨fun a x hx => v.chart a x (h.domain hx),
    fun a x hx => v.fixed a x (h.fixed hx)⟩

omit [FiniteDirect.Regularity] in
lemma EqOn.sub (v : EqOn R T U) (h : Sub S R) : EqOn S T U :=
  fun a x hx => v a x (h.domain hx)

def Sub.proj (h : Sub S R) (x : Germ R k) : Germ S k :=
  ofData S (rep x) ((valid x).sub h)

lemma Sub.rep_eq (h : Sub S R) (x : Germ R k) :
    EqOn S (rep (h.proj x)) (rep x) := rep_ofData _ _ _

lemma Sub.of_data (h : Sub S R) (v : Valid R T) :
    h.proj (ofData R T v) = ofData S T (v.sub h) :=
  ofData_eq.mpr ((rep_ofData _ _ v).sub h)

lemma Sub.proj_eq (h : Sub S R) (x y : Germ R k) :
    h.proj x = h.proj y ↔ EqOn S (rep x) (rep y) := ofData_eq

lemma Sub.proj_pull (h : Sub S R) (u : V m → V k) (x : Germ R k) :
    h.proj (pull u x) = pull u (h.proj x) := by
  apply ofData_eq.mpr
  exact ((rep_pull u x).sub h).trans ((h.rep_eq x).pull u).symm

def Sub.map (h : Sub S R) : Strip.Map (obj R) (obj S) where
  app x := h.proj x
  natural u x := h.proj_pull u x

lemma same_domain {S R : Region n} (he : S.K = R.K) {u v : Germ R k}
    (hg : EqOn S (rep u) (rep v)) : u = v :=
  (eq_iff u v).mpr fun a x hx => hg a x (he.symm ▸ hx)

end FiniteTransport.Box
