import HigherRealBarExt

/-!
# The double complex of an extension

Horizontal and vertical lengths refer to tuples in the quotient and
in the ambient group, respectively. Differentials commute, so all
identities are written without a totalization convention.
-/

noncomputable section
namespace HaefligerThurston.Homogeneous

abbrev Bi (X Y A : Type) (p q : ℕ) := C X (C Y A q) p

variable {X Y A : Type} [AddCommGroup A] {p q : ℕ}

abbrev H : Bi X Y A p q →+ Bi X Y A (p+1) q := δ

def V : Bi X Y A p q →+ Bi X Y A p (q+1) :=
  { toFun := fun F u => δ (F u)
    map_zero' := funext fun _ => map_zero _
    map_add' := fun _ _ => funext fun _ => map_add _ _ _ }

lemma H_apply (F : Bi X Y A p q) (u : Vec X (p+1)) (v : Vec Y q) :
    H F u v = δ (fun w => F w v) u := by
  simp only [H,δ_apply,Finset.sum_apply,Pi.smul_apply]

lemma V_apply (F : Bi X Y A p q) (u : Vec X p) : V F u = δ (F u) := rfl

lemma VH (F : Bi X Y A p q) : V (H F) = H (V F) := by
  funext u
  simp only [V_apply,H,δ_apply,map_sum,map_zsmul]

lemma HH (F : Bi X Y A p q) : H (H F) = 0 := square F
lemma VV (F : Bi X Y A p q) : V (V F) = 0 := funext fun _ => square _

def Rel (S : Set Y) (F : Bi X Y A p q) : Prop := ∀ u, OnZero S (F u)

lemma Rel.H {S : Set Y} {F : Bi X Y A p q} (h : Rel S F) : Rel S (Homogeneous.H F) := by
  intro u v hv
  rw [H_apply, show (fun w => F w v) = 0 from funext fun w => h w v hv, map_zero]
  rfl

namespace Extension

variable {N G Q : Type} [Group N] [Group G] [Group Q] {E : Extension N G Q}

def Diag (E : Extension N G Q) (F : Bi Q G A p q) : Prop :=
  ∀ (g : G) u v, F (L (E.p g) ∘ u) (L g ∘ v) = F u v

lemma Diag.H {F : Bi Q G A p q} (h : E.Diag F) : E.Diag (Homogeneous.H F) := by
  intro g u v
  rw [H_apply, H_apply]
  change pull (L (E.p g)) (δ (fun w => F w (L g ∘ v))) u = _
  rw [← δ_pull,show pull (L (E.p g)) (fun w => F w (L g ∘ v)) = fun w => F w v from
    funext fun w => h g w v]

lemma Diag.V {F : Bi Q G A p q} (h : E.Diag F) : E.Diag (Homogeneous.V F) := by
  intro g u v
  change pull (L g) (δ (F (L (E.p g) ∘ u))) v = _
  rw [← δ_pull,show pull (L g) (F (L (E.p g) ∘ u)) = F u from
    funext fun w => h g u w]
  rfl

lemma Diag.sub {F B : Bi Q G A p q} (h : E.Diag F) (h' : E.Diag B) : E.Diag (F-B) :=
  fun g u v => by simp only [Pi.sub_apply,h g,h' g]

lemma Diag.at_kernel {F : Bi Q G A p q} (h : E.Diag F) (u : Vec Q p) :
    E.KernelInv (F u) := by
  intro a
  ext v
  have t := h (E.j a) u v
  rw [E.pj,show L (1:Q) ∘ u = u by ext; simp [L]] at t
  exact t

lemma solve_H {F : Bi Q G A (p+1) (q+1)} (h : E.Diag F) (hc : H F = 0) :
    ∃ B : Bi Q G A p (q+1), E.Diag B ∧ H B = F := by
  let B : Bi Q G A p (q+1) := fun u v => F (Fin.cons (E.p (v 0)) u) v
  refine ⟨B, ?_, ?_⟩
  · intro g u v
    have t := h g (Fin.cons (E.p (v 0)) u) v
    rw [map_cons] at t
    simpa only [B,Function.comp_apply,L,map_mul] using t
  · ext u v
    have ht : δ (fun w => F w v) = 0 := by
      ext w; rw [← H_apply,hc]; rfl
    have he := ins_δ (E.p (v 0)) (fun w => F w v)
    rw [ht, map_zero, eq_comm, sub_eq_zero] at he
    rw [H_apply]
    exact congrFun he.symm u

lemma solve_V {F : Bi Q G A (p+1) (q+2)} {S : Set G} (hS : E.Side S)
    (h : E.Diag F) (hc : V F = 0) (hr : Rel S F)
    (hN : ∀ u, Exact (pull E.j (F u))) :
    ∃ B : Bi Q G A (p+1) (q+1), E.Diag B ∧ V B = F ∧ Rel S B := by
  choose b hb hb' hbS using fun u => E.extend_relative hS (F u) (h.at_kernel u)
    (congrFun hc u) (hN u) (hr u)
  let B : Bi Q G A (p+1) (q+1) :=
    fun u => pull (L (E.s (u 0))⁻¹) (b (L (u 0)⁻¹ ∘ u))
  refine ⟨B, ?_, ?_, ?_⟩
  · intro g u v
    let x := E.p g * u 0
    have he : L (L (E.p g) (u 0))⁻¹ ∘ (L (E.p g) ∘ u) = L (u 0)⁻¹ ∘ u := by
      ext; simp [L,mul_assoc]
    obtain ⟨a,ha⟩ := E.diff ((E.s x)⁻¹ * g) (E.s (u 0))⁻¹ (by
      simp [E.ps,x,mul_assoc])
    have hv : L (E.s x)⁻¹ ∘ (L g ∘ v) = L (E.j a) ∘ (L (E.s (u 0))⁻¹ ∘ v) := by
      ext i; simp only [L,Function.comp_apply,← mul_assoc,ha]
    unfold B
    rw [Function.comp_apply,he,pull_apply,show L (E.p g) (u 0) = x from rfl,hv]
    exact congrFun (hb _ a) _
  · ext u v
    rw [V_apply]
    unfold B
    rw [δ_pull,hb',pull_apply]
    have he : E.p (E.s (u 0))⁻¹ = (u 0)⁻¹ := by simp [E.ps]
    rw [← he]
    exact h _ _ _
  · intro u v hv
    exact hbS _ _ (fun i => hS.stable _ _ (hv i))

end Extension
end HaefligerThurston.Homogeneous
