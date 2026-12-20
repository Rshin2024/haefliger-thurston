import FiniteDirect.StripMayer

/-! # Extending compatible cycle evaluations over a finite union

On an intersection we choose linear primitives for boundaries by lifting
corrected generators, starting in degree one. This lets us change one
evaluation away from cycles before gluing the two maps on generators.
-/
noncomputable section
namespace HTNegative.Reverse
open FiniteOrderTools Strip
open scoped Classical

variable {X : Obj} {α V : Type} [AddCommGroup V] [vmod : Module ℤ V] {m : ℕ}

private lemma gen_supported {P : Part X} {x : X.simplex m} (hx : P.mem x) :
    P.Support (X.gen x) := by
  intro y hy
  have e : y = x := by simpa [Obj.gen] using hy
  exact e.symm ▸ hx

/-- On supported boundaries the linear operator is a right inverse to the
differential, and its chosen primitives stay in the given part. -/
private theorem lift_d (P : Part X) (r : X.Reduced) (low : P.AcyclicOn m) :
    ∃ K : X.Ch m →ₗ[ℤ] X.Ch (m+1), ∀ z : X.Ch (m+1), P.Support z →
      P.Support (K (X.d m z)) ∧ X.d m (K (X.d m z)) = X.d m z := by
  induction m with
  | zero =>
    refine ⟨0, fun z _ => ⟨P.support_zero 1, ?_⟩⟩
    exact (r.d_one _).trans (r.d_one _).symm
  | succ m ih =>
    obtain ⟨K,hK⟩ := ih (fun p hp => low p (hp.trans (Nat.le_succ m)))
    have give (x : X.simplex (m+1)) :
        ∃ u : P.obj.Ch (m+2), P.mem x →
          X.d (m+1) (P.incl.push _ u) = X.gen x - K (X.d m (X.gen x)) := by
      by_cases hx : P.mem x
      · have hs := gen_supported hx
        obtain ⟨hk,ek⟩ := hK _ hs
        obtain ⟨w,hw,ew⟩ := low m le_rfl _ (hs.sub hk) (by rw [map_sub,ek,sub_self])
        obtain ⟨u,hu⟩ := Part.support_iff.mp hw
        exact ⟨u,fun _ => (congrArg (X.d (m+1)) hu).trans ew⟩
      exact ⟨0,fun h => (hx h).elim⟩
    choose u hu using give
    let T := (P.incl.push (m+2)).comp (Finsupp.linearCombination ℤ u)
    refine ⟨T, fun z hz => ⟨P.support_incl _, ?_⟩⟩
    have eq := Obj.on_support ((X.d (m+1)).comp T)
      (LinearMap.id - K.comp (X.d m)) (X.d (m+1) z) (by
        intro x hx
        simp only [T,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
          Obj.gen,Finsupp.linearCombination_single,one_smul]
        exact hu x (hz.d x hx))
    change X.d (m+1) (T (X.d (m+1) z)) =
      X.d (m+1) z - K (X.d m (X.d (m+1) z)) at eq
    rw [X.d_sq,map_zero,sub_zero] at eq
    exact eq

private theorem glue_pair (P Q : Part X) (r : X.Reduced)
    (low : (P.inter Q).AcyclicOn m)
    (F G : X.Ch (m+1) →ₗ[ℤ] V)
    (agree : ∀ z : X.Ch (m+1), (P.inter Q).Support z → X.d m z = 0 → F z = G z) :
    ∃ A : X.Ch (m+1) →ₗ[ℤ] V,
      (∀ z : X.Ch (m+1), P.Support z → X.d m z = 0 → A z = F z) ∧
      (∀ z : X.Ch (m+1), Q.Support z → A z = G z) := by
  have hmod : vmod = AddCommGroup.toIntModule V := Subsingleton.elim _ _
  subst vmod
  obtain ⟨K,hK⟩ := lift_d _ r low
  let L := K.comp (X.d m)
  let B := F.comp (LinearMap.id - L) + G.comp L
  have cross (z : X.Ch (m+1)) (hz : (P.inter Q).Support z) : B z = G z := by
    obtain ⟨hk,ek⟩ := hK z hz
    change F (z - K (X.d m z)) + G (K (X.d m z)) = G z
    rw [agree _ (hz.sub hk) (by rw [map_sub,ek,sub_self]),map_sub,sub_add_cancel]
  let f : X.simplex (m+1) → V := fun x =>
    if P.mem x then B (X.gen x) else G (X.gen x)
  let A := Finsupp.linearCombination ℤ f
  have ev (x : X.simplex (m+1)) : A (X.gen x) = f x := by
    rw [Obj.gen]
    exact (Finsupp.linearCombination_single ..).trans (one_smul _ _)
  refine ⟨A, ?_, ?_⟩
  · intro z hz he
    have eq : A z = B z := by
      apply Obj.on_support A B
      intro x hx
      exact (ev x).trans (ite_eq_left (hz x hx))
    rw [eq]
    change F (z - K (X.d m z)) + G (K (X.d m z)) = F z
    rw [he,map_zero,sub_zero,map_zero,add_zero]
  · intro z hz
    apply Obj.on_support A G
    intro x hx
    rw [ev]
    by_cases h : P.mem x
    · exact (ite_eq_left h).trans (cross _ (gen_supported ⟨h,hz x hx⟩))
    exact ite_eq_right h

private theorem inter_low (P : α → Part X) (i : α) (S : Finset α) (r : X.Reduced)
    (low : ∀ T ⊆ insert i S, T.Nonempty → Acyclic (Part.all P T).obj m) :
    ((P i).inter (Part.any P S)).AcyclicOn m := by
  rw [Part.inter_any]
  apply Part.mayer _ _ r
  · intro j hj
    rw [Part.all_pair]
    exact low _ (Finset.insert_subset_insert i (Finset.singleton_subset_iff.mpr hj))
      ⟨i,Finset.mem_insert_self ..⟩
  · intro T hT ht
    rw [Part.all_inter P i T (Finset.card_pos.mp (by omega))]
    exact (low _ (Finset.insert_subset_insert i hT)
      ⟨i,Finset.mem_insert_self ..⟩).mono (Nat.sub_le _ _)

/-- The crossing boundary can be filled on the intersection, so the cycle
splits as a sum of cycles on the two sides. -/
private theorem agree_union (P : α → Part X) (S : Finset α) (r : X.Reduced)
    (low : ∀ T ⊆ S, T.Nonempty → Acyclic (Part.all P T).obj m)
    (F G : X.Ch (m+1) →ₗ[ℤ] V)
    (agree : ∀ i ∈ S, ∀ z : X.Ch (m+1), (P i).Support z → X.d m z = 0 → F z = G z)
    (z : X.Ch (m+1)) (hz : (Part.any P S).Support z) (he : X.d m z = 0) :
    F z = G z := by
  induction S using Finset.induction_on generalizing z with
  | empty =>
    have e : z = 0 := by
      apply Finsupp.support_eq_empty.mp
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨i,hi,_⟩ := hz x hx
      exact Finset.notMem_empty _ hi
    rw [e,map_zero,map_zero]
  | @insert i S hi ih =>
    have s := Finset.subset_insert i S
    have h := inter_low P i S r low
    rw [Part.any_insert] at hz
    obtain ⟨u,v,hu,hv,rfl⟩ := hz.split
    rw [map_add] at he
    have eu := eq_neg_of_add_eq_zero_left he
    have cross : ((P i).inter (Part.any P S)).Support (X.d m u) := by
      have hv' : (Part.any P S).Support (X.d m u) := by rw [eu]; exact hv.d.neg
      exact fun x hx => ⟨hu.d x hx,hv' x hx⟩
    obtain ⟨a,ha,ea⟩ : ∃ a : X.Ch (m+1), ((P i).inter (Part.any P S)).Support a ∧
        X.d m a = X.d m u := by
      cases m with
      | zero => exact ⟨0,Part.support_zero _ _,(r.d_one _).trans (r.d_one _).symm⟩
      | succ p => exact h p le_rfl _ cross (X.d_sq u)
    have hu' : (P i).Support (u-a) := hu.sub (ha.mono fun _ g => g.1)
    have hv' : (Part.any P S).Support (v+a) := hv.add (ha.mono fun _ g => g.2)
    have eu' := agree i (Finset.mem_insert_self ..) _ hu' (by rw [map_sub,ea,sub_self])
    have ev' := ih (fun T ht => low T (ht.trans s)) (fun j hj => agree j (s hj))
      _ hv' (by rw [map_add,ea,add_comm,he])
    rw [show u+v = (u-a)+(v+a) by abel,map_add F,map_add G,eu',ev']

theorem glue {X : Obj} {α V : Type} [AddCommGroup V] [Module ℤ V] {m : ℕ}
    (P : α → Part X) (S : Finset α) (r : X.Reduced)
    (low : ∀ T ⊆ S, T.Nonempty → Acyclic (Part.all P T).obj m)
    (F : α → X.Ch (m+1) →ₗ[ℤ] V)
    (compat : ∀ i ∈ S, ∀ j ∈ S, ∀ z : X.Ch (m+1), (P i).Support z →
      (P j).Support z → X.d m z = 0 → F i z = F j z) :
    ∃ A : X.Ch (m+1) →ₗ[ℤ] V, ∀ i ∈ S, ∀ z : X.Ch (m+1),
      (P i).Support z → X.d m z = 0 → A z = F i z := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert i S hi ih =>
    have s := Finset.subset_insert i S
    obtain ⟨B,hB⟩ := ih (fun T ht => low T (ht.trans s))
      (fun j hj k hk => compat j (s hj) k (s hk))
    have eq (z : X.Ch (m+1)) (hz : ((P i).inter (Part.any P S)).Support z)
        (he : X.d m z = 0) : F i z = B z := by
      rw [Part.inter_any] at hz
      refine agree_union (fun j => (P i).inter (P j)) S r ?_ (F i) B ?_ z hz he
      · intro T hT hne
        rw [Part.all_inter P i T hne]
        exact low _ (Finset.insert_subset_insert i hT) ⟨i,Finset.mem_insert_self ..⟩
      · intro j hj w hw ew
        have hwj : (P j).Support w := hw.mono fun _ g => g.2
        exact (compat i (Finset.mem_insert_self ..) j (s hj) w
          (hw.mono fun _ g => g.1) hwj ew).trans (hB j hj _ hwj ew).symm
    obtain ⟨A,hA,hAB⟩ := glue_pair _ _ r (inter_low P i S r low) (F i) B eq
    refine ⟨A, ?_⟩
    intro j hj z hz he
    rcases Finset.mem_insert.mp hj with e|hj
    · subst j
      exact hA z hz he
    exact (hAB z (hz.mono fun _ h => ⟨j,hj,h⟩)).trans (hB j hj z hz he)

end HTNegative.Reverse
