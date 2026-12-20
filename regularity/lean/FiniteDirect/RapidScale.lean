import FiniteDirect.RapidLog
import FiniteDirect.SlotGeometry

/-! A scale on the smooth group and the associated germ subgroup.
We prove support and decay for every representative of a germ. -/
noncomputable section
namespace FiniteOrderTools.Rapid
open FiniteOrderTools.Local Filter Metric

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x y : ℕ → Diff E}

def Sequences (x : ℕ → Diff E) :=
  Both wt x ∧ ∃ r, ∀ i, Inside (x i).val r

def allSeries (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Subgroup (ℕ → Diff E) where
  carrier := {x | Sequences x}
  one_mem' := ⟨Both.one wt,0,fun _ _ _ => rfl⟩
  mul_mem' := by
    rintro u v ⟨hx,r,hr⟩ ⟨hy,s,hs⟩
    exact ⟨hx.mul hy wt_nn,max r s,fun i => (hr i).mul (hs i)⟩
  inv_mem' := by
    rintro u ⟨hx,r,hr⟩
    exact ⟨hx.inv,r,fun i => (hr i).inv⟩

def toGerm (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    (ℕ → Diff E) →* Tail (Diff E) where
  toFun := tail
  map_one' := rfl
  map_mul' _ _ := rfl

def tails (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  (allSeries E).map (toGerm E)

lemma Sequences.mem (h : Sequences x) : tail x ∈ tails E :=
  Subgroup.mem_map.mpr ⟨x,h,rfl⟩

variable [ProperSpace E]

lemma Sequences.congr (h : Sequences x) (e : tail x = tail y) : Sequences y := by
  have he : x =ᶠ[cofinite] y := by rw [Nat.cofinite_eq_atTop];exact tail_eq.mp e
  obtain ⟨h,r,u⟩ := h
  choose c hc using fun i => support (y i)
  obtain ⟨b,hb⟩ := ((eventually_cofinite.mp he).image c).exists_le
  refine ⟨h.congr he,max b r,fun i => ?_⟩
  by_cases eq : x i = y i
  · rw [←eq]
    exact fun p hp => u i p ((le_max_right b r).trans_lt hp)
  · have e' : c i ≤ b := hb _ ⟨i,eq,rfl⟩
    exact fun p hp => hc i p ((e'.trans (le_max_left _ r)).trans_lt hp)

lemma tails_iff : tail x ∈ tails E ↔ Sequences x := by
  refine ⟨fun h => ?_,Sequences.mem⟩
  obtain ⟨y,hy,e⟩ := Subgroup.mem_map.mp h
  exact Sequences.congr hy e

def near (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (b m : ℕ) : Set (Diff E) :=
  {u | Inside u.val b ∧ Size (move u) m (tol m) ∧ Size (move u⁻¹) m (tol m)}

def scale (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E] :
    Scale (Diff E) where
  K := tails E
  U := near E
  enlarge := by
    rintro b b' m h u ⟨hu,v,w⟩
    exact ⟨fun p hp => hu p (lt_of_le_of_lt (by exact_mod_cast h) hp),v,w⟩
  diagonal b u h := Sequences.mem
    ⟨⟨diagonal fun i => (h i).2.1,diagonal fun i => (h i).2.2⟩,b,fun i => (h i).1⟩
  rapid u h := by
    obtain ⟨⟨hu,hv⟩,r,hr⟩ := tails_iff.mp h
    obtain ⟨b,hb⟩ := exists_nat_ge r
    refine ⟨b,fun m => ?_⟩
    filter_upwards [hu.eventual m,hv.eventual m] with i hi hj
    exact ⟨fun p hp => hr i p (hb.trans_lt hp),hi,hj⟩

lemma scale_iff : tail x ∈ (scale E).K ↔ Sequences x := tails_iff

theorem preserved : Slots.Preserved (scale E) := by
  intro g z
  obtain ⟨u,hu,rfl⟩ := (scale E).out z
  obtain ⟨h,r,hr⟩ := scale_iff.mp hu
  obtain ⟨s,hs⟩ := support g
  let f : ℕ → Diff E := fun _ => g
  change tail (f*u*f⁻¹) ∈ (scale E).K
  apply scale_iff.mpr
  refine ⟨h.conjugate wt_nn isClosed_univ convex_univ
    (fun i p hp => False.elim (hp (Set.mem_univ p))) (Controlled.const wt Set.univ g),
    max (max s r) s, fun i => ?_⟩
  exact (hs.mul (hr i)).mul hs.inv

end FiniteOrderTools.Rapid
