import ThinArrayBox
import ThinArrayOne

/-!
# Identification of the compact tail mark with the thin array group

Every representative supported in the thin boxes off a finite set can
be replaced there by the identity. The global estimates then give an
array of compactly supported smooth diffeomorphisms with a single
witness. Conversely, forgetting compact support is faithful on germs.
-/

noncomputable section
namespace HaefligerThurston.ThinArray
open Rapid Filter Metric

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  {a : Weight I} {w : Witness a} {x : I → Equiv.Perm (D × P)}

lemma Over.marked {u : I → Diff (D × P)} (h : Over w u) :
    (underlying_fast h.decay).classOf ∈ (thinRegion a D P).mark := by
  obtain ⟨R,hr,hR⟩ := h.supports
  exact ⟨w,_,underlying_fast h.decay,⟨R,hr,Eventually.of_forall hR⟩,rfl⟩

def forget (a : Weight I) : arrays a D P →* (thinRegion a D P).mark where
  toFun u := by
    refine ⟨⟨germ (underlying I _ u.val),?_⟩,?_⟩
    · obtain ⟨w,h⟩ := arrays_iff.mp u.property
      exact (underlying_fast h.decay).classOf.property
    · obtain ⟨w,h⟩ := arrays_iff.mp u.property
      exact h.marked
  map_one' := Subtype.ext (Subtype.ext rfl)
  map_mul' _ _ := Subtype.ext (Subtype.ext rfl)

lemma forget_eq {u v : arrays a D P} :
    forget a u = forget a v ↔ project a u = project a v := by
  rw [project_eq,← Subtype.val_inj,← Subtype.val_inj]
  change germ (underlying I _ u.val) = germ (underlying I _ v.val) ↔ _
  rw [germ_eq]
  exact ⟨fun h => h.mono (fun _ hi => Subtype.ext hi),
    fun h => h.mono (fun _ hi => congrArg Subtype.val hi)⟩

variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ P]

lemma compact_representative (h : Fast w x) (k : (thinRegion a D P).Fits w x) :
    ∃ u : I → Diff (D × P), Over w u ∧ underlying I _ u =ᶠ[cofinite] x := by
  classical
  obtain ⟨R,hr,hR⟩ := k
  let good (i : I) := ∀ p ∉ box D P (w.val i) R, x i p = p
  have active (i : I) (hi : good i) : Inside (x i) R := by
    intro p hp
    exact hi p (fun he => hp.not_ge (mem_closedBall_zero_iff.mp
      (box_ball (w.nonneg i) hr he)))
  let u (i : I) : Diff (D × P) := if hi : good i then
    ⟨x i,h.smooth i,h.inv.smooth i,R,active i hi⟩ else 1
  have he : underlying I _ u =ᶠ[cofinite] x := by
    filter_upwards [hR] with i hi
    change (u i).val = x i
    unfold u
    rw [dite_eq_left (show good i from hi)]
  have hd : Decays w.val u := by
    apply decays_of_eventual
    intro n
    obtain ⟨b,hb,hk⟩ := h.1.norm n
    refine ⟨b,hb,?_⟩
    filter_upwards [he] with i hi
    have e : move (u i) = drift x i := by
      funext z
      change (underlying I _ u i) z - z = x i z - z
      rw [hi]
    rw [e]
    exact hk i
  refine ⟨u,⟨hd.both w.diverge,R,hr,?_⟩,he⟩
  intro i
  unfold u
  by_cases hi : good i
  · rw [dite_eq_left hi]
    exact hi
  · rw [dite_eq_right hi]
    exact fun _ _ => rfl

theorem forget_surjective (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    Function.Surjective (forget a (D:=D) (P:=P)) := by
  intro g
  obtain ⟨w,x,h,k,e⟩ := Region.out g.property
  obtain ⟨u,hu,he⟩ := compact_representative h k
  refine ⟨⟨u,w,hu⟩,Subtype.ext ?_⟩
  rw [e]
  exact Subtype.ext (germ_eq.mpr he)

def compactEquiv (a : Weight I) (D P : Type)
    [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :
    tails a D P ≃* (thinRegion a D P).mark := by
  let f := project (D:=D) (P:=P) a
  let g := forget (D:=D) (P:=P) a
  let s := Function.surjInv (project_surjective a D P)
  have hs (u) : f (s u) = u := Function.surjInv_eq _ _
  have e (x : arrays a D P) : g (s (f x)) = g x := forget_eq.mpr (hs _)
  let F : tails a D P →* (thinRegion a D P).mark :=
    { toFun := g ∘ s
      map_one' := by rw [Function.comp_apply,← map_one f,e,map_one]
      map_mul' x y := by
        simp only [Function.comp_apply]
        rw [← map_mul g]
        apply forget_eq.mpr
        change f (s (x*y)) = f (s x*s y)
        rw [hs,map_mul,hs,hs] }
  apply MulEquiv.ofBijective F
  constructor
  · intro x y he
    have h : f (s x) = f (s y) := forget_eq.mp he
    rwa [hs,hs] at h
  · intro u
    obtain ⟨x,rfl⟩ := forget_surjective a D P u
    exact ⟨f x,e x⟩

end HaefligerThurston.ThinArray
