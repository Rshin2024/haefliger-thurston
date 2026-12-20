import HigherRealRatTransfer

/-! Recovery of ordinary group cocycles at the bottom of the double
complex. The resulting implication uses no external comparison square. -/

noncomputable section
namespace HaefligerThurston.RationalCE.Double
open Homogeneous WeightedCE Hopf ExteriorAlgebra

variable {L M : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing M] [LieAlgebra ℚ M]
  {ts : Terms} {p : ℕ}

def scalar (L : Type) [LieRing L] [LieAlgebra ℚ L] : E L →ₐ[ℚ] ℚ :=
  ExteriorAlgebra.lift ℚ ⟨0,by simp⟩

lemma scalar_only : Only 0 (scalar L).toLinearMap := by
  intro n hn z hz
  cases n with
  | zero => contradiction
  | succ n =>
    refine W_succ_induction (P := fun z => scalar L z = 0) hz ?_ ?_
    · intro x _ v _
      rw [map_mul,scalar,ExteriorAlgebra.lift_ι_apply,LinearMap.zero_apply,zero_mul]
    · intro u v i j; rw [map_add,i,j,add_zero]

def embed (L : Type) [LieRing L] [LieAlgebra ℚ L] : ℚ →ₗ[ℚ] Forms L where
  toFun c := (scalar L).toLinearMap.smulRight (constant L c)
  map_add' a b := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.smulRight_apply,map_add,smul_add,LinearMap.add_apply]
  map_smul' a b := by
    apply LinearMap.ext
    intro z
    simp only [LinearMap.smulRight_apply,map_smul,LinearMap.smul_apply,RingHom.id_apply]
    exact smul_comm _ _ _

lemma embed_apply (c : ℚ) (z : E L) (x : L) : (embed L c z).val x = scalar L z * c := rfl

lemma embed_const (c : ℚ) : Const (embed L c) := fun _ _ => rfl

lemma embed_only (c : ℚ) : Only 0 (embed L c) := by
  intro k hk z hz
  change (scalar L).toLinearMap z • constant L c = _
  rw [scalar_only k hk z hz, zero_smul]

def extract (L : Type) [LieRing L] [LieAlgebra ℚ L] : Forms L →ₗ[ℚ] ℚ :=
  (atPoint 0).comp (LinearMap.applyₗ 1)

lemma extract_apply (f : Forms L) : extract L f = (f 1).val 0 := rfl

lemma extract_natural (u : L →ₗ⁅ℚ⁆ M) (c : ℚ) :
    extract L (liftForm u (embed M c)) = c := by
  change (embed M c (outer u.toLinearMap 1)).val (u 0) = _
  rw [embed_apply,outer_one,map_one,one_mul]

variable [FiniteDimensional ℚ L] [FiniteDimensional ℚ M]
  {ha : AssociativeOn ts L} {hb : AssociativeOn ts M}

lemma embed_closed (c : ℚ) : D (ρ ts) (embed L c) = 0 := by
  apply ((embed_only c).differential _).ext Only.zero
  intro z hz
  rw [(embed_const c).derivative, d_one_mem hz,map_zero,neg_zero];rfl

lemma embed_equiv {f : C (GroupOf ha) ℚ p} (h : Homogeneous.Inv f) :
    (coeffs ha).Equivariant (post (embed L) f) := by
  intro g;funext v
  rw [Motion.move_apply,post_apply,post_apply,(embed_const _).invariant]
  exact congrArg _ (congrFun (h g) v)

lemma extract_invariant {X : Cell ha p} (he : (coeffs ha).Equivariant X) (hd : vert X = 0) :
    Homogeneous.Inv (post (extract L) X) := by
  intro g;funext v
  rw [pull_apply,post_apply,post_apply,← he.eval g v]
  change ((X (Homogeneous.L g ∘ v)) 1).val 0 =
    ((X (Homogeneous.L g ∘ v)) 1).val (law ts g.log 0)
  exact (constant_at_one (f:=X _) (ts:=ts) (congrFun hd _) _).symm

theorem exact_pullback [LieRing.IsNilpotent L] [LieRing.IsNilpotent M]
    (ha : AssociativeOn ts L) (hb : AssociativeOn ts M) (ht : Normalized ts)
    {u : L →ₗ⁅ℚ⁆ M} (kill : WeightedCE.Kills u (p+1))
    {f : C (GroupOf hb) ℚ (p+2)} (hi : Homogeneous.Inv f) (hc : δ f = 0) :
    Homogeneous.Exact (pull (send ha hb u) f) := by
  have hr : Row 0 (post (embed M) f) := fun _ => embed_only _
  have hd : vert (post (embed M) f) = 0 :=
    funext fun v => embed_closed (f v)
  obtain ⟨X,he,_,dx,vx⟩ := bottom ha ht kill (embed_equiv hi) hr
    (by rw [δ_post,hc,map_zero]) hd
  refine ⟨_,extract_invariant he vx,?_⟩
  rw [δ_post,dx]
  exact funext fun v => extract_natural u (f (send ha hb u ∘ v))

end HaefligerThurston.RationalCE.Double
