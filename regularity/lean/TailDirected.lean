import TailArrays

/-!
# Passage from finite support systems to their directed union

Each normalized chain is in some stage. Inclusions are injective on
the bar chains by a graded retraction built from a set map. The
retraction itself need not commute with the differential.
-/

namespace HaefligerThurston.Tail.Stages

open Refinement Refinement.Tuples Bar

noncomputable section

variable {E I : Type} [Group E]

def retract (S : Subgroup E) (g : E) : S := by
  classical
  exact if h : g ∈ S then ⟨g,h⟩ else 1

lemma retract_mem {S : Subgroup E} {g : E} (h : g ∈ S) : S.subtype (retract S g) = g := by
  simp [retract,h]

@[simp] lemma retract_one (S : Subgroup E) : retract S 1 = 1 := by
  apply Subtype.ext
  exact retract_mem S.one_mem

theorem inclusion_injective (S : Subgroup E) : Function.Injective (push S.subtype) := by
  apply Function.LeftInverse.injective (g := relabel (retract S))
  intro z
  have e : retract S ∘ S.subtype = id :=
    funext (fun x => Subtype.ext (retract_mem x.property))
  rw [push,relabel_comp _ (map_one _),e,relabel_id]

lemma finite_labels (z : Bar E) :
    ∃ xs : List E, ∀ f : E → E, (∀ a ∈ xs, f a = a) → relabel f z = z := by
  obtain ⟨w,rfl⟩ := raw_surj _ z
  induction w using FreeAbelianGroup.induction_on with
  | zero => exact ⟨[],fun _ _ => by simp⟩
  | of xs =>
    refine ⟨normTuple xs,fun f hf => ?_⟩
    change relabel f (gen xs) = gen xs
    have e : (normTuple xs).map f = (normTuple xs).map id := List.map_congr_left hf
    rw [relabel_gen,e,List.map_id,gen_normalize]
  | neg _ ih =>
    obtain ⟨xs,hx⟩ := ih
    exact ⟨xs,fun f hf => by rw [map_neg,map_neg,hx f hf]⟩
  | add _ _ ih ik =>
    obtain ⟨xs,hx⟩ := ih
    obtain ⟨ys,hy⟩ := ik
    refine ⟨xs ++ ys,fun f hf => ?_⟩
    rw [map_add,map_add,hx f (fun _ h => hf _ (List.mem_append_left _ h)),
      hy f (fun _ h => hf _ (List.mem_append_right _ h))]

variable [Nonempty I] {A : I → Subgroup E} (hd : Directed (· ≤ ·) A)
  (hu : ⨆ i, A i = ⊤)

include hd hu

lemma cover (xs : List E) : ∃ i, ∀ a ∈ xs, a ∈ A i := by
  induction xs with
  | nil => exact ⟨Classical.arbitrary I,by simp⟩
  | cons x xs ih =>
    obtain ⟨i,hi⟩ := ih
    have e : x ∈ ⨆ i, A i := by rw [hu]; exact Subgroup.mem_top _
    obtain ⟨j,hj⟩ := (Subgroup.mem_iSup_of_directed hd).mp e
    obtain ⟨k,ik,jk⟩ := hd i j
    refine ⟨k,fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl|h
    · exact jk hj
    · exact ik (hi _ h)

theorem lift_chain {n : ℕ} {z : Bar E} (hz : z ∈ grade E n) :
    ∃ i, ∃ y ∈ grade (A i) n, push (A i).subtype y = z := by
  obtain ⟨xs,hx⟩ := finite_labels z
  obtain ⟨i,hi⟩ := cover hd hu xs
  refine ⟨i,relabel (retract (A i)) z,relabel_grade _ hz,?_⟩
  rw [push,relabel_comp _ (retract_one _)]
  exact hx _ (fun a ha => retract_mem (hi a ha))

theorem lift_cycle {n : ℕ} {z : Bar E} (hz : z ∈ grade E n) (dz : diff E z = 0) :
    ∃ i, ∃ y ∈ grade (A i) n, diff _ y = 0 ∧ push (A i).subtype y = z := by
  obtain ⟨i,y,hy,e⟩ := lift_chain hd hu hz
  exact ⟨i,y,hy,inclusion_injective _ (by rw [push_diff,e,dz,map_zero]),e⟩

theorem lower {p : ℕ} (h : ∀ i, Vanishes (A i) p) : Vanishes E p := by
  intro n hn l z hz dz
  obtain ⟨i,y,hy,dy,e⟩ := lift_cycle hd hu hz dz
  obtain ⟨w,hw,dw⟩ := h i n hn l _ hy dy
  exact ⟨push (A i).subtype w,push_grade _ hw,by rw [← push_diff,dw,e]⟩

theorem represent {n : ℕ} (x : ReducedH E n) :
    ∃ i, ∃ y : ReducedH (A i) n, rmap (A i).subtype n y = x := by
  obtain ⟨z,rfl⟩ := cls_surj _ _ x
  obtain ⟨i,y,hy,dy,e⟩ := lift_cycle hd hu z.property.1.1 z.property.2
  have r : y ∈ reduced (A i) := by
    have g : low E z.val = 0 := z.property.1.2
    apply AddMonoidHom.mem_ker.mpr
    apply inclusion_injective (A i)
    have a : (A i).subtype.comp (1 : A i →* A i) =
        (1 : E →* E).comp (A i).subtype := by
      apply MonoidHom.ext
      intro t
      rfl
    rw [low,push_comp,a,← push_comp,e,map_zero]
    exact g
  exact ⟨i,cls _ n ⟨y,⟨hy,r⟩,dy⟩,congrArg (cls (reduced E) n) (Subtype.ext e)⟩

theorem equality {i j : I} {n : ℕ} (x : ReducedH (A i) n) (y : ReducedH (A j) n)
    (h : rmap (A i).subtype n x = rmap (A j).subtype n y) :
    ∃ k, ∃ hi : A i ≤ A k, ∃ hj : A j ≤ A k,
       rmap (Subgroup.inclusion hi) n x = rmap (Subgroup.inclusion hj) n y := by
  obtain ⟨u,rfl⟩ := cls_surj _ _ x
  obtain ⟨v,rfl⟩ := cls_surj _ _ y
  rw [rmap_cls,rmap_cls,← sub_eq_zero,← map_sub,cls_zero] at h
  obtain ⟨w,hw,_,dw⟩ := h
  change diff E w = push (A i).subtype u.val - push (A j).subtype v.val at dw
  obtain ⟨m,t,ht,et⟩ := lift_chain hd hu hw
  obtain ⟨r,ir,jr⟩ := hd i j
  obtain ⟨k,rk,mk⟩ := hd r m
  refine ⟨k,ir.trans rk,jr.trans rk,?_⟩
  rw [rmap_cls,rmap_cls,← sub_eq_zero,← map_sub,cls_zero]
  let s := push (Subgroup.inclusion mk) t
  have hs : s ∈ grade (A k) (n+1) := push_grade _ ht
  refine ⟨s,hs,positive_reduced hs,?_⟩
  apply inclusion_injective (A k)
  change push (A k).subtype (diff _ (push (Subgroup.inclusion mk) t)) =
    push (A k).subtype (push (Subgroup.inclusion (ir.trans rk)) u.val -
      push (Subgroup.inclusion (jr.trans rk)) v.val)
  rw [push_diff,push_comp,map_sub,push_comp,push_comp]
  change diff E (push (A m).subtype t) = push (A i).subtype u.val - push (A j).subtype v.val
  rw [et,dw]

end
end HaefligerThurston.Tail.Stages
