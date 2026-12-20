import PlaceGraph
import ThinPlotJoint

/-!
# Packing commutes with evaluation in a passive parameter

Reorder the factors to put the simplex parameter among the passive
coordinates. The point formula does not change that parameter, so
the characterization of the moved graph works on each slice.
-/

noncomputable section
namespace HaefligerThurston.Placement
open Rapid Metric Real

variable {I S T D P : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P]
  {B : Plan I S}

def arrange (T D P : Type) [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup P] [NormedSpace ℝ P] :
    (T × Space D P) ≃L[ℝ] Space D (T × P) where
  toFun z := (z.2.1,z.2.2.1,z.1,z.2.2.2)
  invFun z := (z.2.2.1,z.1,z.2.1,z.2.2.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

def put (t : T) (z : Space D P) := arrange T D P (t,z)

lemma put_inj (t : T) : Function.Injective (put (D:=D) (P:=P) t) :=
  fun _ _ h => congrArg Prod.snd ((arrange T D P).injective h)

lemma put_eq {t u : T} {x y : Space D P} (e : put t x = put u y) : t = u ∧ x = y :=
  Prod.mk.inj ((arrange T D P).injective e)

lemma put_out (z : Space D (T × P)) : ∃ t : T, ∃ x : Space D P, z = put t x :=
  ⟨z.2.2.1,(z.1,z.2.1,z.2.2.2),rfl⟩

lemma put_point (B : Plan I S) (i : I) (t : T) (x : Space D P) :
    B.point i (put t x) = put t (B.point i x) := rfl

lemma put_linear (g : Diff (T × Space D P)) (t : T) (z : Space D P) :
    act (linearChange (arrange T D P) g) (put t z) =
      arrange T D P (act g (t,z)) := rfl

lemma put_inverse (g : Diff (Space D (T × P))) (t : T) (z : Space D P) :
    act (linearChange (arrange T D P).symm g) (t,z) =
      (arrange T D P).symm (act g (put t z)) := rfl

lemma Plan.Graph.slice {x : I → Diff (Space D P)} {y : S → Diff (Space D P)}
    {X : I → Diff (Space D (T × P))} {Y : S → Diff (Space D (T × P))}
    (h : B.Graph x y) (k : B.Graph X Y) (t : T)
    (he : ∀ i z, act (X i) (put t z) = put t (act (x i) z)) (o : S) (z : Space D P) :
    act (Y o) (put t z) = put t (act (y o) z) := by
  by_cases hz : z = act (y o) z
  · rw [← hz]
    by_contra hn
    obtain ⟨i,hi,q,hq,hp⟩ := (k _ _ _ (Ne.symm hn)).mp rfl
    obtain ⟨u,p,rfl⟩ := put_out q
    rw [put_point] at hq
    obtain ⟨rfl,hp'⟩ := put_eq hq
    rw [he,put_point] at hp
    have hne : z ≠ B.point i (act (x i) p) := by
      intro e
      rw [← e] at hp
      exact hn hp.symm
    exact hne (hz.trans ((h _ _ _ hne).mpr ⟨i,hi,p,hp',rfl⟩))
  · apply (k _ _ _ (fun e => hz (put_inj _ e))).mpr
    obtain ⟨i,hi,p,hp,hq⟩ := (h _ _ _ hz).mp rfl
    exact ⟨i,hi,put t p,by rw [put_point,hp],by rw [he,put_point,hq]⟩

end HaefligerThurston.Placement
