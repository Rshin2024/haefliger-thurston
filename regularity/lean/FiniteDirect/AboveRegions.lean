import FiniteDirect.AboveBox
import FiniteDirect.GermSphereQuotient

/-!
# Separating the supports of traces of faces

The projection from the cube to the boundary is one-to-one over the
relative interior of any face. A sufficiently small open patch in that
face can therefore be made to appear only in a designated open slab.
-/
noncomputable section
namespace FiniteOrderTools.FiniteGerms.Above
open Hur Filter
open scoped Topology unitInterval

variable {k : ℕ}

def project (k : ℕ) : C(B k,S (k+1)) := (globe k).comp (box k)

def Inside (i : Fin (k+2)) (u : B k) : Prop :=
  ∀ j, j ≠ i → (project k u).val j ≠ 0

lemma inside_open (i : Fin (k+2)) : IsOpen {u | Inside i u} := by
  unfold Inside
  rw [Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro j
  by_cases h : j = i
  · simp [h]
  · simp only [h,ne_eq,not_false_eq_true,true_implies]
    exact isOpen_ne_fun ((continuous_apply j).comp (project k).continuous.subtype_val)
      continuous_const

lemma inside_exists (hk : 0 < k) (i : Fin (k+2)) : ∃ u : B k, Inside i u := by
  let z : S k := stdSimplex.barycenter
  let v : SphereGlue.Edge k := ⟨insert i z,i,insert_zero i z⟩
  obtain ⟨t,ht⟩ := project_surjective hk v
  obtain ⟨u,rfl⟩ := box_surjective k t
  have e : project k u = insert i z := congrArg Subtype.val ht
  refine ⟨u,fun j h => ?_⟩
  obtain ⟨q,rfl⟩ := Fin.exists_succAbove_eq h
  rw [e,insert_other]
  simp [z,stdSimplex.barycenter_apply]
  positivity

lemma inside_rim (hk : 0 < k) {i : Fin (k+2)} {u : B k} (h : Inside i u) :
    ¬ Rim (box k u) := by
  intro he
  have ht : project k u = stdSimplex.vertex 0 := globe_vertex_eq _ he
  have e : ∃ j : Fin (k+1), j.succ ≠ i := by
    by_contra! b
    have c : (⟨0,by omega⟩ : Fin (k+1)) = ⟨1,by omega⟩ :=
      Fin.succ_injective _ ((b _).trans (b _).symm)
    exact Nat.zero_ne_one (congrArg Fin.val c)
  obtain ⟨j,hj⟩ := e
  apply h j.succ hj
  rw [ht]
  exact Pi.single_eq_of_ne (Fin.succ_ne_zero j) (1:ℝ)

lemma inside_unique (hk : 0 < k) {i : Fin (k+2)} {u v : B k} (h : Inside i u)
    (e : project k u = project k v) : u = v := by
  have a : SphereGlue.project k (box k u) = SphereGlue.project k (box k v) := Subtype.ext e
  have nr := inside_rim hk h
  exact box_unique ((project_fibers a).resolve_right (fun b => nr b.1)) nr

lemma inside_patch (hk : 0 < k) {i : Fin (k+2)} {u : B k} (h : Inside i u)
    {V : Set (B k)} (ho : IsOpen V) (hv : u ∈ V) :
    ∃ U : Set (S k), IsOpen U ∧ U.Nonempty ∧
      ∀ v z, project k v = insert i z → z ∈ U → v ∈ V := by
  let U := (insert i) ⁻¹' (project k '' Vᶜ)ᶜ
  have hu : IsOpen U :=
    ((ho.isClosed_compl.isCompact.image (project k).continuous).isClosed.isOpen_compl).preimage
      (insert i).continuous
  have z0 : (project k u).val i = 0 := by
    obtain ⟨j,hj⟩ := globe_rim k (box k u)
    have e : j = i := by_contra fun e => h j e hj
    exact e ▸ hj
  obtain ⟨z,hz⟩ := insert_of_zero i (project k u) z0
  refine ⟨U,hu,⟨z,?_⟩,?_⟩
  · rintro ⟨v,hv',he⟩
    exact hv' ((inside_unique hk h (hz.symm.trans he.symm)) ▸ hv)
  · intro v t e he
    by_contra a
    exact he ⟨v,a,e⟩

variable [NeZero k]

lemma inside_decrease {i : Fin (k+2)} {u : B k} (h : Inside i u) :
    ∃ v : B k, Inside i v ∧ v 0 < u 0 := by
  have nr := inside_rim (Nat.pos_of_ne_zero (NeZero.ne k)) h
  have hu : 0 < (u 0).val := lt_of_le_of_ne (u 0).property.1
    (fun e => nr ((box_rim_iff u).mpr ⟨0,.inl (Subtype.ext e.symm)⟩))
  let a (t : ℝ) := Function.update u 0 (Set.projIcc 0 1 zero_le_one t)
  have c : Continuous a := continuous_const.update _ continuous_projIcc
  have e : a (u 0).val = u := by simp [a]
  have ho : ∀ᶠ t in 𝓝 (u 0).val, Inside i (a t) :=
    ((inside_open i).preimage c).mem_nhds (by change Inside i _; rw [e]; exact h)
  obtain ⟨t,ht,hi,ht'⟩ := (ho.and (lt_mem_nhds hu)).exists_lt
  refine ⟨a t,hi,?_⟩
  unfold a
  rw [Function.update_self,Set.projIcc_of_mem _ (show t ∈ I from
    ⟨le_of_lt ht',ht.le.trans (u 0).property.2⟩)]
  exact ht

lemma separate (S : Finset (Fin (k+2))) (hs : S.Nonempty) :
    ∃ i ∈ S, ∃ c : I, (∃ u, Inside i u ∧ u 0 < c) ∧
      ∀ j ∈ S.erase i, ∃ u, Inside j u ∧ c < u 0 := by
  choose u hu using inside_exists (Nat.pos_of_ne_zero (NeZero.ne k))
  obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun j => u j 0) hs
  obtain ⟨v,hv,hlt⟩ := inside_decrease (hu i)
  obtain ⟨c,hc,hd⟩ := exists_between hlt
  exact ⟨i,hi,c,⟨v,hv,hc⟩,fun j hj =>
    ⟨u j,hu j,hd.trans_le (hmin j (Finset.mem_erase.mp hj).2)⟩⟩

end FiniteOrderTools.FiniteGerms.Above
