import FiniteDirect.Order
import FiniteDirect.GermNerve

/-!
# The group nerve in adjacent coordinates

The vertex set of a one-object groupoid is a point. The adjacent
labels are unconstrained elements of G. An arrow from i to j is
reconstructed as the prefix at j times the inverse prefix at i.
-/

noncomputable section
variable [FiniteDirect.Regularity]
namespace FiniteOrderTools.FiniteGerms
open scoped Topology
namespace Nerve

variable {k m : ℕ}

variable {G : Type} [Group G]


def edgesG (x : Lists G k) : Fin k → G := fun i => x.val i.castSucc i.succ

def prefixG (a : Fin k → G) : IX k → G :=
  Fin.induction (motive := fun _ => G) 1 (fun i u => a i * u)

omit [FiniteDirect.Regularity] in
lemma prefixG_zero (a : Fin k → G) : prefixG a 0 = 1 := rfl

omit [FiniteDirect.Regularity] in
lemma prefixG_succ (a : Fin k → G) (i : Fin k) :
    prefixG a i.succ = a i * prefixG a i.castSucc :=
  Fin.induction_succ ..

def expandG (a : Fin k → G) : Lists G k :=
  ⟨fun i j => prefixG a j * (prefixG a i)⁻¹,
    fun i => mul_inv_cancel _,fun i j l => by
      rw [←mul_assoc,inv_mul_cancel_right]⟩

omit [FiniteDirect.Regularity] in
lemma prefixG_edges (x : Lists G k) (i : IX k) : prefixG (edgesG x) i = x.val 0 i := by
  induction i using Fin.induction with
  | zero => exact (prefixG_zero _).trans (x.property.identity _).symm
  | succ i ih =>
    rw [prefixG_succ,ih]
    exact (x.property.product _ _ _).symm

omit [FiniteDirect.Regularity] in
lemma expandG_edges (x : Lists G k) : expandG (edgesG x) = x := by
  apply Subtype.ext
  funext i j
  change prefixG (edgesG x) j * (prefixG (edgesG x) i)⁻¹ = _
  rw [prefixG_edges,prefixG_edges,x.property.product 0 i j,mul_inv_cancel_right]

omit [FiniteDirect.Regularity] in
lemma edgesG_expand (a : Fin k → G) : edgesG (expandG a) = a := by
  funext i
  change prefixG a i.succ * (prefixG a i.castSucc)⁻¹ = a i
  rw [prefixG_succ,mul_inv_cancel_right]

def groupEquiv (G : Type) [Group G] (k : ℕ) : Lists G k ≃ (Fin k → G) :=
  ⟨edgesG,expandG,expandG_edges,edgesG_expand⟩

variable [TopologicalSpace G]

omit [FiniteDirect.Regularity] in
lemma continuous_edgesG (G : Type) [Group G] [TopologicalSpace G] (k : ℕ) :
    Continuous (edgesG (G:=G) (k:=k)) :=
  continuous_pi fun i => (continuous_apply i.succ).comp
    ((continuous_apply i.castSucc).comp continuous_subtype_val)

omit [FiniteDirect.Regularity] in
lemma continuous_prefixG [IsTopologicalGroup G] (i : IX k) :
    Continuous (fun a : Fin k → G => prefixG a i) := by
  induction i using Fin.induction with
  | zero => exact continuous_const
  | succ i ih =>
    simp only [prefixG_succ]
    exact (continuous_apply _).mul ih

def groupHomeo (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (k : ℕ) :
    Lists G k ≃ₜ (Fin k → G) where
  toEquiv := groupEquiv G k
  continuous_toFun := continuous_edgesG _ _
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    apply continuous_pi
    intro j
    exact (continuous_prefixG j).mul (continuous_prefixG i).inv

omit [FiniteDirect.Regularity] in
lemma edgesG_restrict (v : IX m → IX k) (x : Lists G k) (i : Fin m) :
    edgesG (restrictG G v x) i = x.val (v i.castSucc) (v i.succ) := rfl

omit [FiniteDirect.Regularity] in
lemma edgesG_neutral (G : Type) [Group G] (k : ℕ) :
    edgesG (neutral G k) = fun _ => (1:G) := rfl

end Nerve
end FiniteOrderTools.FiniteGerms
