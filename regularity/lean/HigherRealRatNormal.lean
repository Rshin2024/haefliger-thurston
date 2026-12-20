import HigherRealRatLattice

/-! The vertical and horizontal equations for an extension with a
right coefficient action. The prism is equivariant also on values. -/

noncomputable section
namespace HaefligerThurston.RationalCE
open Homogeneous

variable {N G Q A B : Type} [Group N] [Group G] [Group Q] [AddCommGroup A] [Module ℚ A]
  [AddCommGroup B] [Module ℚ B] {n p q : ℕ}
  {E : Extension N G Q} {T : Motion G A}

/-- The invariant coefficient module of the kernel, expressed using
a linear section of the inclusion. -/
structure Fixed (E : Extension N G Q) (T : Motion G A) (R : Motion Q B) where
  back : B →ₗ[ℚ] A
  front : A →ₗ[ℚ] B
  retract : ∀ b, front (back b) = b
  fixed : ∀ a, (∀ i, T.tr (E.j i) a = a) → back (front a) = a
  equiv : ∀ g b, T.tr g (back b) = back (R.tr (E.p g) b)

namespace Motion

def Kernel (E : Extension N G Q) (T : Motion G A) (f : C G A n) :=
  ∀ i, T.move (E.j i) f = f

def Diagonal (E : Extension N G Q) (T : Motion G A) (F : Bi Q G A p q) :=
  ∀ g u, T.move g (F (L (E.p g) ∘ u)) = F u

lemma Kernel.restrict {f : C G A n} (h : Kernel E T f) :
    (T.along E.j).Equivariant (pull E.j f) := by
  intro a;ext v
  have he : E.j ∘ (L a ∘ v) = L (E.j a) ∘ (E.j ∘ v) := funext fun i => map_mul _ _ _
  rw [move_apply,pull_apply,he]
  exact congrFun (h a) _

lemma Kernel.extend {f : C G A (n+1)} (h : Kernel E T f) (hc : δ f = 0)
    (he : (T.along E.j).Exact (pull E.j f)) :
    ∃ b : C G A n, Kernel E T b ∧ δ b = f := by
  obtain ⟨b,hb,db⟩ := he
  let u := E.j ∘ E.ret
  refine ⟨prism u id n f + pull E.ret b, ?_, ?_⟩
  · intro a
    have hu : L (E.j a) ∘ u = u ∘ L (E.j a) := by
      unfold u
      rw [Function.comp_assoc,E.ret_L]
      exact funext fun _ => (map_mul _ _ _).symm
    have hp : T.move (E.j a) (prism u id n f) = prism u id n f := by
      change post _ (pull _ _) = _
      rw [prism_natural u id _ _ hu rfl,post_prism]
      exact congrArg _ (h a)
    have hq : T.move (E.j a) (pull E.ret b) = pull E.ret b := by
      change post _ (pull _ (pull _ _)) = _
      rw [pull_pull, E.ret_L, ← pull_pull,post_pull]
      exact congrArg _ (hb a)
    rw [map_add,hp,hq]
  · have hp := prism_identity u id f
    rw [hc,prism_zero,zero_add,pull_id] at hp
    rw [map_add,hp,δ_pull,db,pull_pull,sub_add_cancel]

namespace Diagonal
variable {F : Bi Q G A p q}

lemma horizontal (h : Diagonal E T F) : Diagonal E T (H F) := by
  intro g u
  have he : ∀ w, T.move g (F (L (E.p g) ∘ w)) = F w := h g
  rw [H,δ_apply,δ_apply,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_zsmul]
  exact congrArg _ (he (u ∘ j.succAbove))

lemma vertical (h : Diagonal E T F) : Diagonal E T (V F) := by
  intro g u
  rw [V_apply,V_apply,← T.δ_move,h]

lemma sub {Y : Bi Q G A p q} (h : Diagonal E T F) (k : Diagonal E T Y) :
    Diagonal E T (F-Y) := by
  intro g u
  rw [Pi.sub_apply,map_sub,h,k];rfl

lemma kernel (h : Diagonal E T F) (u : Vec Q p) : Kernel E T (F u) := by
  intro i
  have ht := h (E.j i) u
  rw [E.pj,show L (1:Q) ∘ u = u by ext;simp [L]] at ht
  exact ht

lemma solve_horizontal {F : Bi Q G A (p+1) (q+1)} (h : Diagonal E T F) (hc : H F = 0) :
    ∃ B : Bi Q G A p (q+1), Diagonal E T B ∧ H B = F := by
  let B : Bi Q G A p (q+1) := fun u v => F (Fin.cons (E.p (v 0)) u) v
  refine ⟨B, ?_, ?_⟩
  · intro g u; ext v
    have ht := congrFun (h g (Fin.cons (E.p (v 0)) u)) v
    rw [map_cons] at ht
    simpa only [move_apply,B,Function.comp_apply,L,map_mul] using ht
  · ext u v
    have ht : δ (fun w => F w v) = 0 := by
      ext w; rw [← H_apply,hc]; rfl
    have he := ins_δ (E.p (v 0)) (fun w => F w v)
    rw [ht, map_zero, eq_comm, sub_eq_zero] at he
    rw [H_apply]
    exact congrFun he.symm u

lemma solve_vertical {F : Bi Q G A (p+1) (q+2)} (h : Diagonal E T F)
    (hc : V F = 0) (hN : (T.along E.j).Acyclic (q+1)) :
    ∃ B : Bi Q G A (p+1) (q+1), Diagonal E T B ∧ V B = F := by
  have aux (u) : δ (pull E.j (F u)) = 0 := by
    rw [δ_pull,show δ (F u) = 0 from congrFun hc u,map_zero]
  choose b hb hb' using fun u => (h.kernel u).extend (congrFun hc u)
    (hN _ (h.kernel u).restrict (aux u))
  let B : Bi Q G A (p+1) (q+1) :=
    fun u => T.move (E.s (u 0))⁻¹ (b (L (u 0)⁻¹ ∘ u))
  refine ⟨B, ?_, ?_⟩
  · intro g u
    let x := E.p g * u 0
    have he : L (L (E.p g) (u 0))⁻¹ ∘ (L (E.p g) ∘ u) = L (u 0)⁻¹ ∘ u := by
      ext;simp [L,mul_assoc]
    obtain ⟨a,ha⟩ := E.diff ((E.s x)⁻¹ * g) (E.s (u 0))⁻¹ (by
      simp [E.ps,x,mul_assoc])
    unfold B
    rw [Function.comp_apply,he,show L (E.p g) (u 0) = x from rfl,
      T.move_mul,← ha,← T.move_mul,hb _ a]
  · funext u
    rw [V_apply]
    unfold B
    rw [T.δ_move,hb']
    have he : E.p (E.s (u 0))⁻¹ = (u 0)⁻¹ := by simp [E.ps]
    rw [← he]
    exact h _ _

end Diagonal
end Motion
end HaefligerThurston.RationalCE
