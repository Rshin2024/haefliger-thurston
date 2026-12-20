import PlaceRelabelSplit

/-!
# Canonical placement on weighted rows, naturality and finite additivity

All maps are on the homology of projected bounded families, and the
integer addressing comes from ordering the slots by weight in each row.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Rows
open Rapid ThinArray AffinePlot Set
open Assembly.Rates (Dominates)

variable {I J S F P : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a : Weight I} {b : Weight J} {c : Weight S} {w : Witness c}
  {p : ℕ} (R : Rows a S) {T : Rows b S} {f : Relabel a b}

def ordinaryValue (o : S) (low : Below (F × P) (p+1)) :=
  (ordinaryPacking R.default_suitable o (low I a)).value

def simultaneousValue (e : w.val = R.L) (low : Below (F × P) (p+1)) :=
  (simultaneousPacking R.default_suitable e (low I a)).value

theorem ordinary_natural (h : f.Parallel R.defaultPlan T.defaultPlan)
    (o : S) (low : Below (F × P) (p+1)) (x : (slots a ℝ (F × P)).Q.H (p+1)) :
    T.ordinaryValue o low ((f.projected ℝ (F × P)).map (p+1) x) = R.ordinaryValue o low x :=
  h.ordinary R.default_numbered T.default_numbered R.default_suitable T.default_suitable o low x

theorem simultaneous_natural (h : f.Parallel R.defaultPlan T.defaultPlan)
    (e : w.val = R.L) (d : w.val = T.L) (hd : Dominates R.D R.L)
    (low : Below (F × P) (p+1)) (x : (slots a ℝ (F × P)).Q.H (p+1)) :
    T.simultaneousValue d low ((f.projected ℝ (F × P)).map (p+1) x) =
      R.simultaneousValue e low x :=
  h.simultaneous R.default_numbered T.default_numbered R.default_suitable T.default_suitable
    e d hd low x

theorem ordinary_partition [Fintype J] (t : I → J) (o : S) (low : Below (F × P) (p+1))
    (x : (slots a ℝ (F × P)).Q.H (p+1)) :
    ∑ j, (R.part (Linear.part t j)).ordinaryValue o low
      ((takeSet a ℝ (F × P) (Linear.part t j)).map (p+1) x) = R.ordinaryValue o low x := by
  have h := congrArg (R.ordinaryValue o low) (partition t x)
  rw [map_sum] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun j _ =>
    ((R.part _).ordinary_natural (R.part_parallel (Linear.part t j)) o low _).symm

theorem simultaneous_partition [Fintype J] (t : I → J) (e : w.val = R.L) (hd : Dominates R.D R.L)
    (low : Below (F × P) (p+1)) (x : (slots a ℝ (F × P)).Q.H (p+1)) :
    ∑ j, (R.part (Linear.part t j)).simultaneousValue (w:=w) e low
      ((takeSet a ℝ (F × P) (Linear.part t j)).map (p+1) x) =
        R.simultaneousValue e low x := by
  have h := congrArg (R.simultaneousValue e low) (partition t x)
  rw [map_sum] at h
  refine Eq.trans ?_ h
  exact Finset.sum_congr rfl fun j _ =>
    ((R.part _).simultaneous_natural (R.part_parallel (Linear.part t j)) e e hd low _).symm

def identity (a : Weight I) : Relabel a a :=
  ⟨Function.Embedding.refl _,1,zero_lt_one,fun _ => (one_mul _).symm.le⟩

lemma identity_project (x : (slots a ℝ (F × P)).Q.H p) :
    ((identity a).projected ℝ (F × P)).map p x = x := by
  obtain ⟨z,rfl⟩ := (slots a ℝ (F × P)).Q.cls_surj _ x
  rw [Assembly.ChainMap.map_cls]
  exact congrArg ((slots a ℝ (F × P)).Q.cls _) (Subtype.ext
    (funext fun i => (identity a).zero_hit z.val i))

theorem ordinary_any {B : Plan I S} (h : B.Suitable a) (X : Numbered B)
    (ho : B.owner = R.owner) (hL : B.L = R.L) (hD : B.D = R.D)
    (o : S) (low : Below (F × P) (p+1)) (x : (slots a ℝ (F × P)).Q.H (p+1)) :
    (ordinaryPacking h o (low I a)).value x = R.ordinaryValue o low x := by
  have k : (identity a).Parallel R.defaultPlan B := ⟨congrFun ho,hL,hD⟩
  have e := k.ordinary R.default_numbered X R.default_suitable h o low x
  rwa [identity_project] at e

theorem simultaneous_any {B : Plan I S} (h : B.Suitable a) (X : Numbered B)
    (ho : B.owner = R.owner) (e : w.val = R.L) (d : w.val = B.L) (hD : B.D = R.D)
    (hd : Dominates R.D R.L) (low : Below (F × P) (p+1))
    (x : (slots a ℝ (F × P)).Q.H (p+1)) :
    (simultaneousPacking h d (low I a)).value x = R.simultaneousValue e low x := by
  have k : (identity a).Parallel R.defaultPlan B := ⟨congrFun ho,d.symm.trans e,hD⟩
  have q := k.simultaneous R.default_numbered X R.default_suitable h e d hd low x
  rwa [identity_project] at q

end HaefligerThurston.Placement.Linear.Rows
