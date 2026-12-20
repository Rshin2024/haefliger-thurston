import FiniteSlotOrdinaryResult

/-!
# Lifting comparison maps to free spectator columns
-/

noncomputable section
namespace HaefligerThurston.FiniteSlot
open Placement.Linear (Model)
open Placement.Linear.Model Refinement FreeAbelianGroup Assembly

variable {M N : Model} {W : Type} {n : ℕ} {z : Col W M}

def push (W : Type) (F : Map M N) : ChainMap (columns W M) (columns W N) where
  f := applyTo F.linear
  grade _ _ h w := F.grade (h w)
  commute _ _ _ := AddMonoidHom.ext (fun _ => F.commute _)

lemma push_injective (W : Type) {F : Map M N} (h : Function.Injective F.linear) :
    Function.Injective (push W F).f :=
  fun _ _ e => AddMonoidHom.ext (fun w => h (DFunLike.congr_fun e w))

lemma cols_cycle (h : z ∈ (columns W M).cycles n) (w) : z w ∈ M.complex.cycles n :=
  ⟨h.1 w,DFunLike.congr_fun (show (columns W M).d z = 0 from h.2) w⟩

lemma cols_lift {v : W → M.A} (h : ∀ w, v w ∈ M.complex.cycles n) :
    lift v ∈ (columns W M).cycles n := by
  have e (w) : lift v w ∈ M.complex.cycles n := on_columns (z:=lift v)
    (D:=M.complex.cycles n) (fun w => by rw [lift_apply_of];exact h w) w
  exact ⟨fun w => (e w).1,AddMonoidHom.ext (fun w => (e w).2)⟩

lemma cols_bounds : z ∈ (columns W M).bounds n ↔ ∀ i : W, z (of i) ∈ M.complex.bounds n := by
  constructor
  · rintro ⟨v,hv,rfl⟩ i
    exact ⟨v (of i),hv (of i),rfl⟩
  intro h
  choose v hv e using h
  refine ⟨lift v,fun w => on_columns (z:=lift v)
    (D:=M.grade (n+1)) (fun i => by rw [lift_apply_of];exact hv i) w,?_⟩
  apply FreeAbelianGroup.lift_ext
  intro i
  change M.d (lift v (of i)) = _
  rw [lift_apply_of]
  exact e i

theorem push_bijective (W : Type) {F : Map M N} (h : Function.Bijective (F.chain.map n)) :
    Function.Bijective ((push W F).map n) := by
  constructor
  · apply ((push W F).map_injective_iff _).mpr
    intro z hz he
    apply cols_bounds.mpr
    exact fun i => (F.chain.map_injective_iff _).mp h.1 _
      (cols_cycle hz (of i)) (cols_bounds.mp he i)
  apply ((push W F).map_surjective_iff _).mpr
  intro z hz
  choose v hv he using fun i : W => (F.chain.map_surjective_iff _).mp h.2 _
    (cols_cycle hz (of i))
  refine ⟨_,cols_lift hv,cols_bounds.mpr ?_⟩
  intro i
  change F.linear (lift v (of i)) - z (of i) ∈ _
  rw [lift_apply_of]
  exact he i

end HaefligerThurston.FiniteSlot
