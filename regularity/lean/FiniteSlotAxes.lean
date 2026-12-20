import FiniteSlotAWResult

/-!
# Constant axes and first-factor splitting in the presence of observations
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot.Product
open Placement.Linear Placement.Linear.Model Refinement
open Assembly

variable {M N L : Model} {A : Action M} {C : Action N} {n p : ℕ}
  (F : Product M N L) {z : L.A}

lemma axis₁_first (x : M.A) : F.first.linear (F.axis₁.linear x) = x := by
  apply on_gen (f:=F.first.linear.comp F.axis₁.linear) (g:=AddMonoidHom.id _)
  intro k u
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,AddMonoidHom.id_apply]
  exact congrArg gen (F.proj₁ _ _)

lemma axis₂_second (x : N.A) : F.second.linear (F.axis₂.linear x) = x := by
  apply on_gen (f:=F.second.linear.comp F.axis₂.linear) (g:=AddMonoidHom.id _)
  intro k u
  rw [AddMonoidHom.comp_apply,Map.linear_gen,Map.linear_gen,AddMonoidHom.id_apply]
  exact congrArg gen (F.proj₂ _ _)

lemma axis₁_second {x : M.A} (h : x ∈ M.grade n) : F.second.linear (F.axis₁.linear x) = 0 := by
  apply eq_of_span (f:=F.second.linear.comp F.axis₁.linear) (g:=0) _ h
  rintro _ ⟨u,rfl⟩
  rw [AddMonoidHom.comp_apply,Map.linear_red,Map.linear_red,AddMonoidHom.zero_apply]
  change red (F.second.f (F.mix.pair u _)) = _
  rw [F.proj₂,red_base]

lemma axis₂_first {x : N.A} (h : x ∈ N.grade n) : F.first.linear (F.axis₂.linear x) = 0 := by
  exact (swap F).axis₁_second h

lemma axis₂_kernel (T : Test A) {R : Test C} {x : N.A} (h : x ∈ R.ker n) :
    F.axis₂.linear x ∈ F.ker T R n := by
  apply map_of_span _ h
  rintro _ ⟨u,v,e,rfl⟩
  rw [map_sub,Map.linear_gen,Map.linear_gen]
  apply pair_gen (R:=F.same T R)
  exact (F.pair_same T R _ _ _ _).mpr ⟨(T.equiv _).refl _,e⟩

lemma axis₁_kernel {T : Test A} (R : Test C) {x : M.A} (h : x ∈ T.ker n) :
    F.axis₁.linear x ∈ F.ker T R n := by
  apply map_of_span _ h
  rintro _ ⟨u,v,e,rfl⟩
  rw [map_sub,Map.linear_gen,Map.linear_gen]
  apply pair_gen (R:=F.same T R)
  exact (F.pair_same T R _ _ _ _).mpr ⟨e,(R.equiv _).refl _⟩

lemma blind (A : Action M) {R : Test C} (h : z ∈ L.block n)
    (g : F.second.linear z ∈ R.ker n) : z ∈ F.ker (Test.blind A) R n := by
  have e : z - F.axis₂.linear (F.second.linear z) ∈ F.ker (Test.blind A) R n := by
    apply map_of_span (f:=AddMonoidHom.id L.A - F.axis₂.linear.comp F.second.linear) _ h
    rintro _ ⟨u,rfl⟩
    rw [AddMonoidHom.sub_apply,AddMonoidHom.id_apply,AddMonoidHom.comp_apply,
      Map.linear_gen,Map.linear_gen]
    apply pair_gen (R:=F.same (Test.blind A) R)
    refine ⟨True.intro,?_⟩
    change R.same (F.second.f u) (F.second.f (F.mix.pair _ _))
    rw [F.proj₂]
    exact (R.equiv _).refl _
  exact (sub_add_cancel z _).symm ▸ AddSubgroup.add_mem _ e (F.axis₂_kernel _ g)

lemma axis_formula (low : Basis.AcyclicBelow M.complex (n+1))
    (hz : z ∈ L.grade (n+1)) (hd : L.d z = 0) :
    L.d (F.fill z) = z - F.axis₁.linear (F.first.linear z) - F.axis₂.linear (F.second.linear z) := by
  have e := F.formula low hz
  rw [hd,map_zero,add_zero] at e
  rw [← Map.comp_linear,← Map.comp_linear]
  exact e

lemma fill_sides (z : L.A) : F.first.linear (F.fill z) = 0 ∧ F.second.linear (F.fill z) = 0 :=
  F.sweep_sides M.primitive z

end HaefligerThurston.FiniteSlot.Product
