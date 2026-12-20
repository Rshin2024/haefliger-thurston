import HigherRealFreeRows
import WeightedCEComparison
import WeightedCEOrdinary

/-! Comparison with the actual horizontal differential of the
semidirect-product exterior algebra. The polynomial change of letters
is fixed, and the two maps on supported words need only intertwine
the polynomial action. -/

noncomputable section
namespace HaefligerThurston.WeightedCE
open Module ExteriorAlgebra Pinned
open scoped TensorProduct

variable {L N V : Type} [LieRing L] [LieAlgebra ℚ L] [LieRing N] [LieAlgebra ℚ N]
    [AddCommGroup V] [Module ℚ V] [LieRingModule N V] [LieModule ℚ N V]
    {P B : Submodule ℚ L} {i p : ℕ}

structure Letters (P : Submodule ℚ L) (N : Type) [LieRing N] [LieAlgebra ℚ N] where
  put : N →ₗ[ℚ] L
  get : L →ₗ[ℚ] N
  land : ∀ x, put x ∈ P
  left : ∀ x, get (put x) = x
  right : ∀ x ∈ P, put (get x) = x
  lie : ∀ x y, put ⁅x,y⁆ = ⁅put x,put y⁆

structure Bridge (D : Letters P N) (B : Submodule ℚ L) (p : ℕ) (V : Type)
    [AddCommGroup V] [Module ℚ V] [LieRingModule N V] [LieModule ℚ N V] where
  encode : E L →ₗ[ℚ] V
  decode : V →ₗ[ℚ] E L
  supported : ∀ v, decode v ∈ W B p
  recover : ∀ v ∈ W B p, decode (encode v) = v
  input : ∀ x, ∀ v ∈ W B p, encode (act (D.put x) v) = ⁅x,encode v⁆
  output : ∀ x v, decode ⁅x,v⁆ = act (D.put x) (decode v)

lemma wedge_mem {f : Fin i → L} (hf : ∀ j, f j ∈ P) : ιMulti ℚ i f ∈ W P i := by
  induction i with
  | zero => rw [ιMulti_zero_apply];exact unit_mem
  | succ n ih => rw [ιMulti_succ_apply];exact cons_mem (hf _) (ih (fun j => hf j.succ))

namespace Letters
variable (D : Letters P N)

lemma get_lie {x y : L} (hx : x ∈ P) (hy : y ∈ P) :
    D.get ⁅x,y⁆ = ⁅D.get x,D.get y⁆ := by
  conv_lhs => rw [←D.right x hx,←D.right y hy]
  rw [←D.lie,D.left]

lemma get_act {x : L} (hx : x ∈ P) {u : E L} (hu : u ∈ W P i) :
    ExteriorAlgebra.map D.get (act x u) =
      CE.act (D.get x) (ExteriorAlgebra.map D.get u) := by
  induction hu using W_induction with
  | scalar r => rw [act_scalar,map_zero,AlgHom.commutes,CE.act_scalar]
  | add _ _ _ _ _ h k => simp only [map_add,h,k]
  | cons _ y _ hy _ ih =>
    rw [act_cons,map_add,map_mul,map_mul,map_apply_ι,map_apply_ι,ih,D.get_lie hx hy,map_mul,map_apply_ι,CE.act_cons]

lemma put_act (x : N) (u : E N) :
    ExteriorAlgebra.map D.put (CE.act x u) =
      act (D.put x) (ExteriorAlgebra.map D.put u) := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap r => rw [CE.act_scalar,map_zero,AlgHom.commutes,act_scalar]
  | add _ _ h k => simp only [map_add,h,k]
  | ι_mul u y ih =>
    rw [CE.act_cons,map_add,map_mul,map_mul,map_apply_ι,map_apply_ι,ih,D.lie,map_mul,map_apply_ι,act_cons]

lemma put_get {u : E L} (hu : u ∈ W P i) :
    ExteriorAlgebra.map D.put (ExteriorAlgebra.map D.get u) = u := by
  induction hu using W_induction with
  | scalar _ => rw [AlgHom.commutes,AlgHom.commutes]
  | add _ _ _ _ _ h k => rw [map_add,map_add,h,k]
  | cons _ y _ hy _ ih =>
    rw [map_mul,map_mul,map_apply_ι,map_apply_ι,D.right y hy,ih]

lemma get_put (u : E N) :
    ExteriorAlgebra.map D.get (ExteriorAlgebra.map D.put u) = u := by
  induction u using CliffordAlgebra.left_induction with
  | algebraMap _ => rw [AlgHom.commutes,AlgHom.commutes]
  | add _ _ h k => rw [map_add,map_add,h,k]
  | ι_mul u x ih => rw [map_mul,map_mul,map_apply_ι,map_apply_ι,D.left,ih]

end Letters

namespace Bridge
variable {D : Letters P N} (F : Bridge D B p V) (S : Semidirect P B)

def up : E L →ₗ[ℚ] CE.Chains ℚ N V :=
  (TensorProduct.map (ExteriorAlgebra.map D.get).toLinearMap F.encode).comp (Tensor.decompose S)

def down : CE.Chains ℚ N V →ₗ[ℚ] E L :=
  TensorProduct.lift (((LinearMap.mul ℚ (E L)).comp
    (ExteriorAlgebra.map D.put).toLinearMap).compl₂ F.decode)

lemma up_pair {u v : E L} (hu : u ∈ W P i) (hv : v ∈ W B p) :
    F.up S (u*v) = ExteriorAlgebra.map D.get u ⊗ₜ[ℚ] F.encode v := by
  rw [up,LinearMap.comp_apply,Tensor.decompose_pair S hu hv,TensorProduct.map_tmul];rfl

lemma down_pair (u : E N) (v : V) :
    F.down (u ⊗ₜ[ℚ] v) = ExteriorAlgebra.map D.put u * F.decode v := by
  rw [down,TensorProduct.lift.tmul];rfl

lemma up_mem {z : E L} (hz : z ∈ bi P B i p) :
    F.up S z ∈ CE.grade ℚ N V i := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro u hu v hv
    rw [F.up_pair S hu hv]
    clear hz
    induction hu using W_induction with
    | scalar r =>
      rw [AlgHom.commutes,Algebra.algebraMap_eq_smul_one,←TensorProduct.smul_tmul']
      apply Submodule.smul_mem
      simpa only [CE.pure,ιMulti_zero_apply] using
        (CE.pure_mem (A:=ℚ) (0 : Fin 0 → N) (F.encode v))
    | add _ _ _ _ _ h k =>
      rw [map_add,TensorProduct.add_tmul];exact Submodule.add_mem _ h k
    | cons _ y _ hy _ ih =>
      rw [map_mul,map_apply_ι,←CE.front_tmul]
      exact CE.front_mem _ ih
  · intro _ _ h k;rw [map_add];exact Submodule.add_mem _ h k

lemma down_mem {z : CE.Chains ℚ N V} (hz : z ∈ CE.grade ℚ N V i) :
    F.down z ∈ bi P B i p := by
  induction hz using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨x,v,rfl⟩ := h
    rw [CE.pure,down_pair,map_apply_ιMulti]
    exact Submodule.mul_mem_mul (wedge_mem fun j => D.land (x j)) (F.supported v)
  | zero => rw [map_zero];exact Submodule.zero_mem _
  | add _ _ _ _ h k => rw [map_add];exact Submodule.add_mem _ h k
  | smul r _ _ h => rw [map_smul];exact Submodule.smul_mem _ _ h

lemma down_up {z : E L} (hz : z ∈ bi P B i p) : F.down (F.up S z) = z := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro u hu v hv
    rw [F.up_pair S hu hv,down_pair,D.put_get hu,F.recover _ hv]
  · intro _ _ h k;rw [map_add,map_add,h,k]


lemma up_front {x : L} (hx : x ∈ P) (z : E L) :
    F.up S (ι ℚ x * z) = CE.front (D.get x) (F.up S z) := by
  rw [up,LinearMap.comp_apply,Tensor.decompose_cons,LinearMap.comp_apply]
  generalize Tensor.decompose S z = w
  induction w using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | tmul u v =>
    rw [Tensor.both_pair,S.onP x hx,sub_zero,map_zero,zero_mul,TensorProduct.tmul_zero,add_zero,
      TensorProduct.map_tmul,TensorProduct.map_tmul,CE.front_tmul]
    simp only [AlgHom.toLinearMap_apply,map_mul,map_apply_ι]

lemma up_act {x : L} (hx : x ∈ P) {z : E L} (hz : z ∈ bi P B i p) :
    F.up S (act x z) = CE.diag (D.get x) (F.up S z) := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro u hu v hv
    have e : F.encode (act x v) = ⁅D.get x,F.encode v⁆ := by
      have h := F.input (D.get x) v hv
      rwa [D.right x hx] at h
    rw [act_mul,map_add,F.up_pair S (S.act_P hx hu) hv,F.up_pair S hu (act_mem S.ideal x hv),
      F.up_pair S hu hv,CE.diag_tmul,D.get_act hx hu,e]
    rfl
  · intro _ _ h k;simp only [map_add,h,k]

lemma up_chain {z : E L} (hz : z ∈ bi P B i p) :
    F.up S (S.hor z) = CE.boundary (F.up S z) := by
  refine Submodule.mul_induction_on hz ?_ ?_
  · intro u hu v hv
    clear hz
    induction hu using W_induction with
    | scalar r =>
      rw [F.up_pair S (scalar_mem r) hv,AlgHom.commutes,CE.boundary_scalar,
        ←Algebra.smul_def,map_smul,S.hor_B hv,smul_zero,map_zero]
    | add _ _ _ _ _ h k => simp only [add_mul,map_add,h,k]
    | cons _ x _ hx hu ih =>
      rw [mul_assoc,S.hor_cons hx,map_sub,F.up_act S hx (Submodule.mul_mem_mul hu hv),
        F.up_front S hx,ih,F.up_front S hx,CE.cartan]
  · intro _ _ h k;simp only [map_add,h,k]

lemma down_front (x : N) (z : CE.Chains ℚ N V) :
    F.down (CE.front x z) = ι ℚ (D.put x) * F.down z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => rw [map_add,map_add,h,k,map_add,mul_add]
  | tmul u v => rw [CE.front_tmul,down_pair,down_pair,map_mul,map_apply_ι,mul_assoc]

lemma down_diag (x : N) (z : CE.Chains ℚ N V) :
    F.down (CE.diag x z) = act (D.put x) (F.down z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | tmul u v =>
    have e : F.decode (CE.action ℚ x v) = act (D.put x) (F.decode v) := F.output _ _
    rw [CE.diag_tmul,map_add,down_pair,down_pair,down_pair,D.put_act,e,act_mul]

lemma down_chain (z : CE.Chains ℚ N V) : S.hor (F.down z) = F.down (CE.boundary z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add _ _ h k => simp only [map_add,h,k]
  | tmul u v =>
    induction u using CliffordAlgebra.left_induction with
    | algebraMap r =>
      rw [CE.boundary_scalar,map_zero,down_pair,AlgHom.commutes,←Algebra.smul_def,
        map_smul,S.hor_B (F.supported v),smul_zero]
    | add _ _ h k => simp only [TensorProduct.add_tmul,map_add,h,k]
    | ι_mul u x ih =>
      rw [←CE.front_tmul,F.down_front,S.hor_cons (D.land x),ih,CE.cartan,map_sub,
        F.down_diag,F.down_front]

def run (H : End ℚ (CE.Chains ℚ N V)) : End ℚ (E L) := F.down.comp (H.comp (F.up S))

theorem horizontal (H : End ℚ (CE.Chains ℚ N V))
    (hup : ∀ v ∈ CE.grade ℚ N V i, H v ∈ CE.grade ℚ N V (i+1))
    (hc : Natural.Contracts H i) (z : E L) (hz : z ∈ bi P B i p) :
    F.run S H z ∈ bi P B (i+1) p ∧
      S.hor (F.run S H z) + F.run S H (S.hor z) = z := by
  refine ⟨F.down_mem (hup _ (F.up_mem S hz)),?_⟩
  simp only [run,LinearMap.comp_apply]
  rw [F.down_chain,F.up_chain S hz,←map_add,hc _ (F.up_mem S hz),F.down_up S hz]

end Bridge
end HaefligerThurston.WeightedCE
