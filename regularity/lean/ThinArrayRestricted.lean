import TailHomology

/-!
# Moving finite bar fillings into a subgroup

A different endomorphism may be used for each finite list. It must fix
the selected boundary labels and carry the selected filling labels into
the subgroup. Injectivity of the original inclusion on bar chains follows
by a set retraction, with no homomorphism condition on that retraction.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Tail Tail.Bar

variable {G H : Type} [Group G] [Group H] {p : ℕ}

lemma labels (z : Bar G) :
    ∃ l : List G, ∀ f g : G → H, (∀ x ∈ l, f x = g x) → relabel f z = relabel g z := by
  obtain ⟨w,rfl⟩ := raw_surj _ z
  induction w using FreeAbelianGroup.induction_on with
  | zero => exact ⟨[],fun _ _ _ => by simp⟩
  | of l =>
    refine ⟨normTuple l,fun f g he => ?_⟩
    change relabel f (gen l) = relabel g (gen l)
    rw [relabel_gen,relabel_gen,List.map_congr_left he]
  | neg _ ih =>
    obtain ⟨l,hl⟩ := ih
    exact ⟨l,fun f g he => by rw [map_neg,map_neg,map_neg,hl f g he]⟩
  | add _ _ ih ik =>
    obtain ⟨l,hl⟩ := ih
    obtain ⟨k,hk⟩ := ik
    refine ⟨l++k,fun f g he => ?_⟩
    rw [map_add,map_add,map_add,hl f g (fun x hx => he _ (List.mem_append_left _ hx)),
      hk f g (fun x hx => he _ (List.mem_append_right _ hx))]

lemma bar_injective {f : H →* G} (hf : Function.Injective f) : Function.Injective (push f) := by
  apply Function.LeftInverse.injective (g:=relabel (Function.invFun f))
  intro z
  have eq : Function.invFun f ∘ f = id := funext (Function.leftInverse_invFun hf)
  rw [push,relabel_comp _ (map_one _),eq,relabel_id]

def CanShrink (f : H →* G) :=
  ∀ (s : List H) (t : List G), ∃ φ : G →* G,
    (∀ x ∈ s, φ (f x) = f x) ∧ ∀ y ∈ t, ∃ x, φ y = f x

theorem restrict_vanishing {f : H →* G} (hf : Function.Injective f)
    (h : CanShrink f) (hv : Vanishes G p) : Vanishes H p := by
  intro n hn hp z hz dz
  obtain ⟨w,hw,dw⟩ := hv n hn hp _ (push_grade f hz) (by rw [← push_diff,dz,map_zero])
  obtain ⟨s,hs⟩ := labels (H:=G) z
  obtain ⟨t,ht⟩ := labels (H:=G) w
  obtain ⟨φ,h₀,h₁⟩ := h s t
  let r := Function.invFun f
  have hr : r 1 = 1 := (congrArg r (map_one f).symm).trans (Function.leftInverse_invFun hf _)
  have ez : push φ (push f z) = push f z := by
    rw [push_comp]
    exact hs _ _ h₀
  have ew : push f (relabel r (push φ w)) = push φ w := by
    rw [push,push,relabel_comp _ hr,relabel_comp _ (map_one _)]
    apply ht
    intro y hy
    obtain ⟨x,hx⟩ := h₁ _ hy
    change f (r (φ y)) = φ y
    rw [hx,show r (f x) = x from Function.leftInverse_invFun hf _]
  refine ⟨_,relabel_grade r (push_grade φ hw),bar_injective hf ?_⟩
  rw [push_diff,ew,← push_diff,dw,ez]

end HaefligerThurston.ThinArray
