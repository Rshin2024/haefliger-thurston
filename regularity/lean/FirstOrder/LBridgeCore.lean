import FirstOrder.MJoint

/-!
# Degreewise prisms and the reduced array model

The unnormalized strip chains and the homogeneous free chains have
the same differential under insertion. Cleaning an inserted prism
gives a reduced primitive. This also works when its two endpoints
send the basepoint to different simplices.
-/

noncomputable section
namespace HTFirst.Local

open FiniteOrderTools FiniteOrderTools.Placement.Linear

variable {n m p k : ℕ} {I J : Type}

/-- A map commuting with all vertex substitutions preserves the base
because all degree-zero arrays coincide. -/
def toModel (F : Strip.Map (obj n I) (obj m J)) :
    Model.Map (X n I) (X m J) where
  f := F.app
  based k := by
    let v : Fin (k+1) → Fin 1 := fun _ => 0
    have he := F.natural v (base n I 0)
    have hv := vertex (n:=m) (I:=J) (F.app (base n I 0))
    rw [hv] at he
    exact he
  pull x v := F.natural v x

/-- An operator on free chains and its degreewise realization agree on
each generator, with no naturality hypothesis needed. -/
def OnGenerators (P : ∀ j, (obj n I).Ch j →ₗ[ℤ] (obj n I).Ch j)
    (M : (X n I).A →+ (X n I).A) : Prop :=
  ∀ {j} (u : Arr n I j), ∃ v : Arr n I j,
    P j ((obj n I).gen u) = (obj n I).gen v ∧
    M (Model.gen (M:=X n I) u) = Model.gen (M:=X n I) v

variable {P Q : ∀ j, (obj n I).Ch j →ₗ[ℤ] (obj n I).Ch j}
    {M N : (X n I).A →+ (X n I).A}

theorem OnGenerators.insert (h : OnGenerators P M) (z : (obj n I).Ch k) :
    (X n I).insert k (P k z) = M ((X n I).insert k z) := by
  apply Strip.Obj.on_support (X:=obj n I)
    (((X n I).insert k).comp (P k)) (M.toIntLinearMap.comp ((X n I).insert k)) z
  intro u _
  obtain ⟨v,hu,hv⟩ := h u
  change (X n I).insert k (P k ((obj n I).gen u)) =
    M ((X n I).insert k ((obj n I).gen u))
  rw [hu]
  exact (Model.insert_basis (M:=X n I) v).trans
    (hv.symm.trans (congrArg M (Model.insert_basis (M:=X n I) u).symm))

/-- On two generator images of equal degree cleaning subtracts the same
constant term. This avoids any assumption about the basepoint of a prism. -/
theorem OnGenerators.clean_sub (h : OnGenerators P M) (g : OnGenerators Q N)
    (z : (X n I).A) : (X n I).clean (M z - N z) = M z - N z := by
  apply Model.on_gen (M:=X n I) (f:=((X n I).clean.comp (M-N))) (g:=M-N) z
  intro j u
  obtain ⟨v,_,he⟩ := h u
  obtain ⟨w,_,hf⟩ := g u
  erw [AddMonoidHom.comp_apply,AddMonoidHom.sub_apply,he,hf,map_sub,Model.clean_gen,
    Model.clean_gen,Model.red,Model.red,sub_sub_sub_cancel_right]

/-- Convert the exact integral prism equation to membership in the
boundary subgroup of the reduced complex. -/
theorem degreewise_homol (hM : OnGenerators P M) (hN : OnGenerators Q N)
    (fill : ∀ {j} (v : (obj n I).Ch (j+1)), (obj n I).d j v = 0 →
      ∃ w : (obj n I).Ch (j+2), (obj n I).d (j+1) w = P (j+1) v - Q (j+1) v)
    (z : (X n I).complex.cycles p) :
    M z.val - N z.val ∈ (X n I).complex.bounds p := by
  cases p with
  | zero =>
    have he : z.val ∈ (X n I).grade 0 := z.property.1
    rw [Model.grade_zero,AddSubgroup.mem_bot] at he
    rw [he,map_zero,map_zero,sub_zero]
    exact AddSubgroup.zero_mem _
  | succ p =>
    let v := (X n I).extract (p+1) z.val
    have hv : (obj n I).d p v = 0 := extract_cycle z.val z.property.1 z.property.2
    have he : (X n I).insert (p+1) v = z.val :=
      Model.insert_extract ((X n I).grade_le _ z.property.1)
    obtain ⟨w,hw⟩ := fill v hv
    refine ⟨(X n I).clean ((X n I).insert (p+2) w), Model.clean_block (Model.insert_block _), ?_⟩
    change (X n I).d _ = _
    erw [← Model.clean_d,← Model.insert_bd (M:=X n I) (n:=p+1) w]
    change (X n I).clean ((X n I).insert (p+1) ((obj n I).d (p+1) w)) = _
    erw [hw,map_sub,hM.insert,hN.insert,he,hM.clean_sub hN]

theorem strip_homol (F G : Strip.Map (obj n I) (obj n I))
    (M N : (X n I).A →+ (X n I).A)
    (hM : ∀ {j} (u : Arr n I j), M (Model.gen (M:=X n I) u) =
      Model.gen (M:=X n I) (F.app u))
    (hN : ∀ {j} (u : Arr n I j), N (Model.gen (M:=X n I) u) =
      Model.gen (M:=X n I) (G.app u))
    (fill : ∀ {j} (v : (obj n I).Ch (j+1)), (obj n I).d j v = 0 →
      ∃ w : (obj n I).Ch (j+2), (obj n I).d (j+1) w = F.push (j+1) v - G.push (j+1) v)
    (z : (X n I).complex.cycles p) : M z.val - N z.val ∈ (X n I).complex.bounds p :=
  degreewise_homol (P:=F.push) (Q:=G.push)
    (fun u => ⟨_,F.push_gen u,hM u⟩) (fun u => ⟨_,G.push_gen u,hN u⟩) fill z

end HTFirst.Local
