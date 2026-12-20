import FirstOrder.PFace
import FirstOrder.PSquare

/-! Commutation of the horizontal matrix with a common differential on slots. -/
noncomputable section
namespace HTFirst.Horizontal
open FiniteOrderTools.Assembly

variable {T G V : Type} [AddCommGroup G] [AddCommGroup V] (D : Horizontal T)

theorem hmap_on (r : ℕ) (x : T → G) (h : ∀ t, D.deg t ≠ r → x t = 0) :
    D.hmap r x = D.gather x := by
  change D.gather (clip {t | D.deg t = r} x) = D.gather x
  congr 1
  funext t
  by_cases e : D.deg t = r
  · simp [clip_apply,e]
  · simp [clip_apply,e,h t e]

theorem hmap_supported (r : ℕ) (x : T → G) (u : T) (hu : D.deg u ≠ r) :
    D.hmap (r+1) x u = 0 := by
  change (∑ t ∈ D.incoming u, D.row t u • clip {t | D.deg t = r+1} x t) = 0
  refine Finset.sum_eq_zero fun t _ => ?_
  by_cases e : D.row t u = 0
  · rw [e, zero_smul]
  have ht : D.deg t ≠ r+1 := by rw [D.step t u e]; omega
  simp [clip_apply,ht]

theorem hmap_sq (r : ℕ) (x : T → G) : D.hmap r (D.hmap (r+1) x) = 0 := by
  rw [D.hmap_on r _ (D.hmap_supported r x)]
  exact D.gather_sq (clip {t | D.deg t = r+1} x)

theorem hmap_commute (L : Slots T G V) (δ : G →+ G) (hδ : ∀ t, L.d t = δ)
    (r : ℕ) (x : T → G) :
    D.hmap r (L.Q.d x) = L.Q.d (D.hmap r x) := by
  classical
  funext u
  change (∑ t ∈ D.incoming u, D.row t u • clip {t | D.deg t = r} (L.Q.d x) t) =
    L.d u (∑ t ∈ D.incoming u, D.row t u • clip {t | D.deg t = r} x t)
  rw [hδ u,map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht : L.Q.d x t = δ (x t) := congrArg (fun f : G →+ G => f (x t)) (hδ t)
  rw [map_zsmul,clip_apply,clip_apply,ht]
  split <;> simp

end HTFirst.Horizontal
