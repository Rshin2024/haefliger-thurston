import Range.MVariant

/-!
# Horizontal exactness of the augmented Čech complex

Delete one variant at a time. To contract a fixed vertical degree,
prepend a representative of the tip. The choice need not commute with
vertical restriction or preserve the base, so the filler is reduced at the end.
-/

noncomputable section
namespace HTRange
open FiniteTransport FiniteOrderTools FiniteOrderTools.Placement.Linear
open FiniteOrderTools.Refinement FiniteOrderTools.Refinement.Tuples
open FiniteOrderTools.AffinePlot.Stairs

variable {n r a k : ℕ} {M : Marks} {U : Set (E n)}

namespace NObj

def del (x : NObj n r M U (a+1) k) (i : Fin (a+1)) : NObj n r M U a k :=
  ⟨x.tip, fun j => x.row (i.succAbove j), fun j => x.over (i.succAbove j)⟩

def prepend (x : NObj n r M U a k) : NObj n r M U (a+1) k where
  tip := x.tip
  row := Fin.cons x.tip.out x.row
  over := by
    intro i
    cases i using Fin.cases with
    | zero => exact Quotient.out_eq _
    | succ j => exact x.over j

theorem prepend_del_zero (x : NObj n r M U a k) : x.prepend.del 0 = x := by
  refine NObj.ext rfl ?_
  intro j
  simp [prepend, del]

theorem prepend_del_succ (x : NObj n r M U (a+1) k) (i : Fin (a+1)) :
    x.prepend.del i.succ = (x.del i).prepend := by
  refine NObj.ext rfl ?_
  intro j
  cases j using Fin.cases with
  | zero => simp [prepend, del]
  | succ j => simp [prepend, del]

/-- The list boundary also includes the empty list, so this works at a = 0. -/
theorem double_del {A : Type} [AddCommGroup A] (x : NObj n r M U (a+2) k)
    (F : NObj n r M U a k → A) :
    (∑ i : Fin (a+2), (-1 : ℤ)^i.val •
      ∑ j : Fin (a+1), (-1 : ℤ)^j.val • F ((x.del i).del j)) = 0 := by
  let read (v : Fin a → Fin (a+2)) : A :=
    F ⟨x.tip, x.row ∘ v, fun i => x.over (v i)⟩
  have h := congrArg (render read)
    (boundary_sq (word (List.ofFn (id : Fin (a+2) → Fin (a+2)))))
  simp only [boundary_word, vector_faces, map_sum, map_zsmul, render_vector, id_eq, map_zero] at h
  exact h

theorem prepend_formula {A : Type} [AddCommGroup A] (x : NObj n r M U (a+1) k)
    (F : NObj n r M U (a+1) k → A) :
    (∑ i : Fin (a+2), (-1 : ℤ)^i.val • F (x.prepend.del i)) +
      (∑ i : Fin (a+1), (-1 : ℤ)^i.val • F ((x.del i).prepend)) = F x := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_smul, prepend_del_zero, Fin.val_succ, pow_succ,
    mul_neg_one, neg_smul, prepend_del_succ, Finset.sum_neg_distrib, neg_add_cancel_right]

end NObj

open Model

/-- Delete variant i without changing the vertical simplex parameter. -/
def hdel (n r : ℕ) (M : Marks) (U : Set (E n)) (a : ℕ) (i : Fin (a+1)) :
    Model.Map (N n r M U (a+1)) (N n r M U a) where
  f x := NObj.del x i
  based _ := rfl
  pull _ _ := rfl

/-- The augmented horizontal boundary, indexed by the number of variants remaining. -/
def hd (n r : ℕ) (M : Marks) (U : Set (E n)) (a : ℕ) :
    (N n r M U (a+1)).A →+ (N n r M U a).A where
  toFun z := ∑ i : Fin (a+1), (-1 : ℤ)^i.val • (hdel n r M U a i).linear z
  map_zero' := by simp
  map_add' x y := by simp only [map_add, smul_add, Finset.sum_add_distrib]

theorem hd_apply (z : (N n r M U (a+1)).A) :
    hd n r M U a z = ∑ i : Fin (a+1), (-1 : ℤ)^i.val • (hdel n r M U a i).linear z :=
  rfl

private theorem hd_gen_map (x : (N n r M U (a+1)).obj k) :
    hd n r M U a (gen x) = ∑ i : Fin (a+1), (-1 : ℤ)^i.val •
      gen ((hdel n r M U a i).f x) := by
  simp only [hd_apply, Map.linear_gen]

theorem hd_gen (x : NObj n r M U (a+1) k) :
    hd n r M U a (gen (M:=N n r M U (a+1)) x) =
      ∑ i : Fin (a+1), (-1 : ℤ)^i.val • gen (M:=N n r M U a) (x.del i) := by
  exact hd_gen_map (n:=n) (r:=r) (a:=a) (M:=M) (U:=U) (k:=k) x

theorem hd_zero_gen (x : NObj n r M U 1 k) :
    hd n r M U 0 (gen (M:=N n r M U 1) x) = gen (M:=N n r M U 0) (x.del 0) := by
  rw [hd_gen, Fin.sum_univ_one, Fin.val_zero, pow_zero, one_smul]

theorem hd_one_gen (x : NObj n r M U 2 k) :
    hd n r M U 1 (gen (M:=N n r M U 2) x) =
      gen (M:=N n r M U 1) (x.del 0) - gen (M:=N n r M U 1) (x.del 1) := by
  rw [hd_gen, Fin.sum_univ_two]
  simp [sub_eq_add_neg]

theorem hd_zero_gen_obj (x : (N n r M U 1).obj k) :
    hd n r M U 0 (gen x) = gen ((hdel n r M U 0 0).f x) :=
  hd_zero_gen (n:=n) (r:=r) (M:=M) (U:=U) (k:=k) x

theorem hd_one_gen_obj (x : (N n r M U 2).obj k) :
    hd n r M U 1 (gen x) = gen ((hdel n r M U 1 0).f x) - gen ((hdel n r M U 1 1).f x) :=
  hd_one_gen (n:=n) (r:=r) (M:=M) (U:=U) (k:=k) x

theorem hd_grade {z : (N n r M U (a+1)).A} (hz : z ∈ (N n r M U (a+1)).grade k) :
    hd n r M U a z ∈ (N n r M U a).grade k := by
  rw [hd_apply]
  exact AddSubgroup.sum_mem _ fun i _ =>
    AddSubgroup.zsmul_mem _ ((hdel n r M U a i).grade hz) _

theorem hd_d (z : (N n r M U (a+1)).A) :
    hd n r M U a ((N n r M U (a+1)).d z) = (N n r M U a).d (hd n r M U a z) := by
  simp only [hd_apply, map_sum, map_zsmul, Map.commute]

theorem hd_sq (z : (N n r M U (a+2)).A) :
    hd n r M U a (hd n r M U (a+1) z) = 0 := by
  apply on_gen (f := (hd n r M U a).comp (hd n r M U (a+1))) (g := 0)
  intro k x
  simp only [AddMonoidHom.comp_apply, hd_gen_map, map_sum, map_zsmul, AddMonoidHom.zero_apply]
  exact NObj.double_del x (gen (M := N n r M U a))

theorem hd_clean (z : (N n r M U (a+1)).A) :
    hd n r M U a ((N n r M U (a+1)).clean z) = (N n r M U a).clean (hd n r M U a z) := by
  apply on_gen (f := (hd n r M U a).comp (N n r M U (a+1)).clean)
    (g := (N n r M U a).clean.comp (hd n r M U a))
  intro k x
  simp only [AddMonoidHom.comp_apply, hd_apply, map_sum, map_zsmul, clean_gen,
    Map.linear_gen, Map.linear_red]

private def pre (n r : ℕ) (M : Marks) (U : Set (E n)) (a : ℕ) :
    (N n r M U a).A →+ (N n r M U (a+1)).A :=
  Model.extend fun _ x => gen (M:=N n r M U (a+1)) (NObj.prepend x)

private theorem pre_gen (x : (N n r M U a).obj k) :
    pre n r M U a (gen (M:=N n r M U a) x) =
      gen (M:=N n r M U (a+1)) (NObj.prepend x) :=
  Model.extend_gen _ _

private theorem pre_block {z : (N n r M U a).A} (hz : z ∈ (N n r M U a).block k) :
    pre n r M U a z ∈ (N n r M U (a+1)).block k := by
  apply map_of_span _ hz
  rintro _ ⟨x,rfl⟩
  rw [pre_gen]
  exact gen_mem _

private theorem pre_zero (z : (N n r M U 0).A) :
    hd n r M U 0 (pre n r M U 0 z) = z := by
  apply on_gen (f := (hd n r M U 0).comp (pre n r M U 0)) (g := AddMonoidHom.id _) z
  intro k x
  rw [AddMonoidHom.comp_apply, pre_gen, hd_zero_gen]
  exact congrArg (gen (M:=N n r M U 0) (n:=k))
    (NObj.prepend_del_zero (n:=n) (r:=r) (M:=M) (U:=U) (a:=0) (k:=k) x)

private theorem pre_contract (z : (N n r M U (a+1)).A) :
    hd n r M U (a+1) (pre n r M U (a+1) z) + pre n r M U a (hd n r M U a z) = z := by
  apply on_gen (f := (hd n r M U (a+1)).comp (pre n r M U (a+1)) +
    (pre n r M U a).comp (hd n r M U a)) (g := AddMonoidHom.id _) z
  intro k x
  simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
    pre_gen, hd_gen_map, hd_gen, map_sum, map_zsmul]
  exact NObj.prepend_formula x (gen (M := N n r M U (a+1)))

/-- Exactness at each nonempty list of variants, on the reduced vertical grade. -/
theorem hd_exact {z : (N n r M U (a+1)).A} (hz : z ∈ (N n r M U (a+1)).grade k)
    (h : hd n r M U a z = 0) :
    ∃ y ∈ (N n r M U (a+2)).grade k, hd n r M U (a+1) y = z := by
  have e := pre_contract z
  rw [h, map_zero, add_zero] at e
  refine ⟨(N n r M U (a+2)).clean (pre n r M U (a+1) z),
    clean_block (pre_block ((N n r M U (a+1)).grade_le _ hz)), ?_⟩
  rw [hd_clean, e, clean_grade hz]

/-- Surjectivity at the column containing the tip and no variants. -/
theorem hd_onto {z : (N n r M U 0).A} (hz : z ∈ (N n r M U 0).grade k) :
    ∃ y ∈ (N n r M U 1).grade k, hd n r M U 0 y = z := by
  refine ⟨(N n r M U 1).clean (pre n r M U 0 z),
    clean_block (pre_block ((N n r M U 0).grade_le _ hz)), ?_⟩
  rw [hd_clean, pre_zero, clean_grade hz]

end HTRange

