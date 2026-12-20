import RankSaturation

/-!
# Elimination of a block after multiplying slice derivatives by a minor

If D X − X D = t, chains surviving t-saturation can be kept alive while
adjoining all X images. The chosen representative is always a cycle.
-/
noncomputable section
namespace HaefligerThurston.Rank
open Module
variable {k M : Type} [Field k] [CharZero k] [AddCommGroup M] [Module k M]
  {B Z : Submodule k M} {X D t : End k M}

lemma drop_scaled (weyl : ∀ v, D (X v) = X (D v) + t v) (com : Function.Commute D t)
    (comm : Function.Commute X t) (h : Stable t B)
    (hd : Stable D B) (hm : Stable X B) (hn : LocNil D)
    (v : M) (hv : D (X v) ∈ sat t B h) : v ∈ sat t B h := by
  by_contra hv'
  obtain ⟨n,hn'⟩ := hn v
  obtain ⟨j,hj,hj'⟩ := last_nonzero (D:=D) hv' ⟨n,by rw [hn'];exact Submodule.zero_mem _⟩
  let K := sat t B h
  have hdv : D^[j+1] (X v) ∈ K := by
    rw [Function.iterate_succ_apply]
    exact iter_in (sat_stable h hd com) hv _
  rw [scale_iter weyl com,Function.iterate_succ_apply',
    K.add_mem_iff_right (sat_stable h hm comm hj')] at hdv
  have e : ((j+1:ℕ):k) • t (D^[j] v) ∈ K := by
    rw [Nat.cast_smul_eq_nsmul];exact hdv
  exact hj (sat_cancel h ((K.smul_mem_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j))).mp e))

lemma survive_scaled_one (weyl : ∀ v, D (X v) = X (D v) + t v) (com : Function.Commute D t)
    (comm : Function.Commute X t) (h : Stable t B)
    (h' : Stable t (B ⊔ LinearMap.range X)) (hd : Stable D B)
    (hm : Stable X B) (hn : LocNil D) (hz : Stable D Z)
    (prev : ∃ z ∈ Z, z ∉ sat t B h) :
    ∃ z ∈ Z, z ∉ sat t (B ⊔ LinearMap.range X) h' := by
  obtain ⟨z,hz',h0⟩ := prev
  obtain ⟨n,he⟩ := hn z
  obtain ⟨j,hj,hj'⟩ := last_nonzero (D:=D) h0 ⟨n,by rw [he];exact Submodule.zero_mem _⟩
  let v := D^[j] z
  let K := sat t B h
  refine ⟨v,iter_in hz hz' _,?_⟩
  rintro ⟨a,ha⟩
  rcases Submodule.mem_sup.mp ha with ⟨u,hu,_,⟨w,rfl⟩,e⟩
  have tv : D (t^[a] v) ∈ K := by
    rw [com.iterate_right a v]
    exact iter_in (sat_stable h h (fun _ => rfl)) hj' _
  rw [←e,map_add,K.add_mem_iff_right (le_sat h (hd hu))] at tv
  have hw := drop_scaled weyl com comm h hd hm hn w tv
  exact hj (sat_dvd h (a:=a) (e ▸ K.add_mem (le_sat h hu) (sat_stable h hm comm hw)))

variable {I : Type}

theorem scaled_subspace (B Z : Submodule k M) (t : End k M)
    (X D : I → End k M)
    (weyl : ∀ i v, D i (X i v) = X i (D i v) + t v)
    (com : ∀ i, Function.Commute (D i) t) (comm : ∀ i, Function.Commute (X i) t)
    (cx : ∀ i j v, X i (X j v) = X j (X i v))
    (cd : ∀ i j, i ≠ j → ∀ v, D i (X j v) = X j (D i v))
    (bx : ∀ i, Stable (X i) B) (bd : ∀ i, Stable (D i) B)
    (zd : ∀ i, Stable (D i) Z) (nil : ∀ i, LocNil (D i))
    (bt : Stable t B) (z : ∃ v ∈ Z, v ∉ sat t B bt)
    (s : Finset I) : ∃ v ∈ Z, ∀ n : ℕ, t^[n] v ∉ cut B X s := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨v,hv,h⟩ := z
    exact ⟨v,hv,fun n hn => h ⟨n,by simpa [cut] using hn⟩⟩
  | @insert i s hi ih =>
    have hs (u : Finset I) : Stable t (cut B X u) :=
      stable_cut bt u (fun j _ => (comm j).symm)
    obtain ⟨y,hy,hn⟩ := ih
    have ht := hs (insert i s)
    rw [cut_insert] at ht ⊢
    obtain ⟨v,hv,e⟩ := survive_scaled_one (weyl i) (com i) (comm i) (hs s) ht
      (stable_cut (bd i) s fun j hj => cd i j (fun h => hi (h ▸ hj)))
      (stable_cut (bx i) s fun j _ => cx i j) (nil i) (zd i)
      ⟨y,hy,by rintro ⟨n,h⟩;exact hn n h⟩
    exact ⟨v,hv,fun n h => e ⟨n,h⟩⟩
end HaefligerThurston.Rank
