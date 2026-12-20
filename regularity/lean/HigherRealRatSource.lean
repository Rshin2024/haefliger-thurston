import HigherRealRatTarget

/-! A finite bar chain lives in a finite-dimensional subalgebra.
The group maps used for this factorization are actual stage maps. -/

noncomputable section
namespace HaefligerThurston.RationalCE.Local
open IntegralBar Finsupp Hopf Double

variable {G H : Type} [Group G] [Group H] {n : ℕ}

lemma push_domain (f : G →* H) (z : Chains ℚ G n) :
    IntegralBar.push f z = Finsupp.mapDomain (fun v => f ∘ v) z := by
  induction z using Finsupp.induction_linear with
  | zero => rw [map_zero,mapDomain_zero]
  | add _ _ i j => rw [map_add,mapDomain_add,i,j]
  | single x r => rw [IntegralBar.push_single,mapDomain_single]

lemma push_injective {f : G →* H} (h : Function.Injective f) :
    Function.Injective (IntegralBar.push (R:=ℚ) (n:=n) f) := by
  intro z w e
  rw [push_domain,push_domain] at e
  exact Finsupp.mapDomain_injective (fun _ _ hv => funext fun i => h (congrFun hv i)) e

lemma lift_chain (f : G →* H) (z : Chains ℚ H n)
    (h : ∀ v ∈ z.support, ∃ w : Fin n → G, f ∘ w = v) :
    ∃ b : Chains ℚ G n, IntegralBar.push f b = z := by
  classical
  have hx : ∀ v : Fin n → H, ∃ w : Fin n → G, v ∈ z.support → f ∘ w = v := by
    intro v
    by_cases hv : v ∈ z.support
    · obtain ⟨u,hu⟩ := h v hv
      exact ⟨u,fun _ => hu⟩
    · exact ⟨fun _ => 1,fun e => (hv e).elim⟩
  choose w hw using hx
  refine ⟨∑ v ∈ z.support, single (w v) (z v),?_⟩
  rw [map_sum]
  refine Eq.trans ?_ (Finsupp.sum_single z)
  exact Finset.sum_congr rfl fun v hv => by rw [IntegralBar.push_single,hw v hv]

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {ts : Terms}

lemma send_injective (ha : AssociativeOn ts L) (hb : AssociativeOn ts M)
    {u : L →ₗ⁅ℚ⁆ M} (h : Function.Injective u) : Function.Injective (send ha hb u) :=
  fun _ _ e => exp_ext ha (h (congrArg Exp.log e))

theorem finite_source [LieRing.IsNilpotent L] (ha : AssociativeOn ts L)
    (z : Chains ℚ (GroupOf ha) (n+1)) (hz : IntegralBar.d z = 0) :
    ∃ U : LieSubalgebra ℚ L, FiniteDimensional ℚ U ∧
      ∃ b : Chains ℚ (GroupOf (close_assoc U ha)) (n+1), IntegralBar.d b = 0 ∧
        IntegralBar.push (send (close_assoc U ha) ha U.incl) b = z := by
  let S := Set.range (fun v : ↥z.support × Fin (n+1) => (v.1.val v.2).log)
  let U := close S
  let g := send (close_assoc U ha) ha U.incl
  have hp : ∀ v ∈ z.support, ∃ w : Fin (n+1) → GroupOf (close_assoc U ha), g ∘ w = v := by
    intro v hv
    have hi (i) : (v i).log ∈ U := inside ⟨(⟨v,hv⟩,i),rfl⟩
    exact ⟨fun i => ⟨⟨_,hi i⟩⟩,rfl⟩
  obtain ⟨b,hb⟩ := lift_chain g z hp
  refine ⟨U,close_finite (Set.finite_range _),b,?_,hb⟩
  apply push_injective (send_injective _ _ (show Function.Injective U.incl from Subtype.val_injective))
  change IntegralBar.push g _ = IntegralBar.push g _
  rw [← push_d,hb,hz,map_zero]

end HaefligerThurston.RationalCE.Local
