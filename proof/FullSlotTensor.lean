import FullSlotSource

/-!
# Scalar comparison and simultaneous comparison for unselected coefficients
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement Set Filter FreeAbelianGroup Assembly
open ThinArray.Slit (Included into)

variable {M : Model} {W : Type} {n p : ℕ} {Y X : Domain M.complex}
  {z : Col W M}

lemma tensor_included (W : Type) (h : Included X Y) : Included (tensor W X) (tensor W Y) :=
  fun n _ hz w => h n (hz w)

lemma tensor_cycle (h : z ∈ (tensor W X).C.cycles n) (w) : z w ∈ X.C.cycles n :=
  ⟨h.1 w,DFunLike.congr_fun (show M.d.comp z = 0 from h.2) w⟩

lemma tensor_lift {v : W → M.A} (h : ∀ w, v w ∈ X.C.cycles n) :
    lift v ∈ (tensor W X).C.cycles n := by
  have e (w) : lift v w ∈ X.C.cycles n := on_columns (z:=lift v)
    (D:=X.C.cycles n) (fun w => by rw [lift_apply_of];exact h w) w
  exact ⟨fun w => (e w).1,AddMonoidHom.ext (fun w => (e w).2)⟩

lemma tensor_bounds : z ∈ (tensor W X).C.bounds n ↔ ∀ i : W, z (of i) ∈ X.C.bounds n := by
  constructor
  · rintro ⟨v,hv,rfl⟩ i
    exact ⟨v (of i),hv (of i),rfl⟩
  intro h
  choose v hv e using h
  refine ⟨lift v,fun w => on_columns (z:=lift v)
    (D:=X.fit (n+1)) (fun i => by rw [lift_apply_of];exact hv i) w,?_⟩
  apply FreeAbelianGroup.lift_ext
  intro i
  change M.d (lift v (of i)) = _
  rw [lift_apply_of]
  exact e i

lemma Computes.columns (W : Type) (h : Computes X Y p) :
    Computes (tensor W X) (tensor W Y) p := by
  let e := tensor_included W h.inside
  refine ⟨e,?_⟩
  intro n hn
  constructor
  · apply ((into e).map_injective_iff _).mpr
    intro x hx he
    apply tensor_bounds.mpr
    exact fun i => h.inject hn (tensor_cycle hx (of i)) (tensor_bounds.mp he i)
  apply ((into e).map_surjective_iff _).mpr
  intro x hx
  choose v hv he using fun i : W => h.onto hn (tensor_cycle hx (of i))
  refine ⟨_,tensor_lift hv,tensor_bounds.mpr ?_⟩
  intro i
  change lift v (of i) - x (of i) ∈ _
  rw [lift_apply_of]
  exact he i

lemma Computes.scalar (h : Computes (tensor Unit X) (tensor Unit Y) p) (e : Included X Y) :
    Computes X Y p := by
  refine ⟨e,?_⟩
  intro n hn
  constructor
  · apply ((into e).map_injective_iff _).mpr
    intro z hz he
    have hx : lift (fun _ : Unit => z) ∈ (tensor Unit X).C.cycles n := tensor_lift (fun _ => hz)
    have k : lift (fun _ : Unit => z) ∈ (tensor Unit Y).C.bounds n :=
      tensor_bounds.mpr (fun _ => by rw [lift_apply_of];exact he)
    simpa only [lift_apply_of] using tensor_bounds.mp (h.inject hn hx k) ()
  apply ((into e).map_surjective_iff _).mpr
  intro z hz
  have hx : lift (fun _ : Unit => z) ∈ (tensor Unit Y).C.cycles n := tensor_lift (fun _ => hz)
  obtain ⟨y,hy,he⟩ := h.onto hn hx
  refine ⟨_,tensor_cycle hy (of ()),?_⟩
  simpa only [AddMonoidHom.sub_apply,lift_apply_of] using! tensor_bounds.mp he ()

end HaefligerThurston.FiniteSlot
