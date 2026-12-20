import HigherRealTorusMultiply

/-! The weighted metric atlas on the actual periodic Laurent algebra. -/

noncomputable section
namespace HaefligerThurston.TorusJets
open Smooth Prefix.Phase Metric WeightedCE WeightedCE.Balls

variable {ι : Type} [Fintype ι] [DecidableEq ι] {b : Frame ι} (J : Type)
  {m n : ℕ} (U : Covering b n m)

lemma local_mono (b : Frame ι) (J : Type) : Monotone (localSpace b J) :=
  fun _ _ h => Loop.zone_mono _ (site_mono (support_mono h))

lemma local_stable (S : Set (Flat b)) : Stable (localSpace b J S) :=
  Loop.stable _ (fun a _ h => site_mixed (support_stable S) a h)

lemma local_empty (b : Frame ι) (J : Type) : localSpace b J ∅ = ⊥ := by
  apply bot_unique
  intro x hx
  apply test_ext (b:=b) (J:=J) (x:=x) (y:=0)
  intro n i m z
  rw [test_off hx _ _ _ (Set.notMem_empty _),map_zero]

lemma local_full (b : Frame ι) (J : Type) : localSpace b J Set.univ = ⊤ := by
  apply top_unique
  intro x _
  apply local_of_closed isClosed_univ
  intro _ _ _ z hz
  exact (hz (Set.mem_univ _)).elim

lemma local_distant {S T : Set (Flat b)} (h : Disjoint S T) :
    Distant (localSpace b J S) (localSpace b J T) :=
  Loop.distant _ (fun _ hx _ hy => disjoint h hx hy)

def partition : Partition (Fin m) (Global b J) where
  θ i := cut J (U.per i)
  total x := by
    apply test_ext (b:=b) (J:=J)
    intro n i m z
    rw [map_sum]
    simp only [test_cut,← Finset.sum_mul,← map_sum,U.total,map_one,one_mul]

lemma partition_into (i : Fin m) (x : Global b J) :
    (partition J U).θ i x ∈ localSpace b J (Balls.region U.c {i} U.δ) := by
  rw [region_single]
  exact cut_local isClosed_closedBall (U.per i) (U.supp i) x

lemma partition_off (i : Fin m) (S : Set (Flat b))
    (ha : ¬ ∃ y ∈ S, dist y (U.c i) ≤ U.δ) (x : Global b J) (hx : x ∈ localSpace b J S) :
    (partition J U).θ i x = 0 := by
  apply cut_zero (U.per i) _ hx
  intro z hz
  exact off (U.supp i) (fun h => ha ⟨_,hz,mem_closedBall.mp h⟩)

lemma partition_split (i : Fin m) (K : Finset (Fin m)) (r : ℝ)
    (hr : 0 < r) (hi : i ∉ K) (h : Far U.c (insert i K) r) :
    ∃ θ : Global b J →ₗ[ℚ] Global b J, (weight b J).Graded θ ∧
      (∀ x ∈ localSpace b J (Balls.region U.c {i} r), θ x = x) ∧
      (∀ x ∈ localSpace b J (Balls.region U.c K r), θ x = 0) ∧
      (∀ x ∈ localSpace b J (Balls.region U.c (insert i K) r),
        θ x ∈ localSpace b J (Balls.region U.c {i} r) ∧
        x-θ x ∈ localSpace b J (Balls.region U.c K r)) := by
  obtain ⟨f,hf,hs,ht⟩ := separate hr hi h
  refine ⟨_,cut_graded J hf,fun _ => cut_fix hf hs,fun _ => cut_zero hf ht,?_⟩
  intro x hx
  apply cut_split hf (region_closed _ _ _) (region_closed _ _ _) hs ht
  refine local_mono b J ?_ hx
  rintro z ⟨j,hj,hz⟩
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact Or.inl ⟨j,Finset.mem_singleton_self j,hz⟩
  · exact Or.inr ⟨j,hj,hz⟩

variable (C : Covering b (Fintype.card ι) m)

lemma chart (i : Fin m) (r : ℝ) (hr : 0 < r)
    (hle : r ≤ radius C.δ (Fintype.card ι)) :
    UniformLocal (weight b J)
      (localSpace b J (Balls.region C.c {i} r))
      (localSpace b J (Balls.region C.c {i} (2*r))) (Fintype.card ι) := by
  rw [region_single,region_single]
  exact in_chart J _ hr (by linarith) (by linarith [C.small])

def atlas : Atlas (Flat b) (Fin m) (Global b J) C.δ (Fintype.card ι) where
  V := localSpace b J
  mono := local_mono b J
  stable := local_stable J
  empty := local_empty b J
  full := local_full b J
  commute _ _ := local_distant J
  c := C.c
  positive := C.positive
  part := partition J C
  localize := partition_into J C
  inactive := partition_off J C
  split i K r hr hi hf := by
    obtain ⟨θ,_,e⟩ := partition_split J C i K r hr hi hf
    exact ⟨θ,e⟩
  ball i r hr hle := by
    obtain ⟨_,_,h⟩ := chart J C i r hr hle
    obtain ⟨H,_,hH,_⟩ := h 1 le_rfl
    exact ⟨H,hH⟩

theorem weighted : WeightedAtlas (atlas J C) (weight b J) where
  part i := cut_graded J (C.per i)
  split i K r hr hi hf := partition_split J C i K r hr hi hf
  ball i r hr hle := by
    obtain ⟨K,hK,h⟩ := chart J C i r hr hle
    refine ⟨K,hK,fun a ha => ?_⟩
    obtain ⟨H,_,hH,hW⟩ := h a ha
    exact ⟨H,hH,hW⟩

end HaefligerThurston.TorusJets
