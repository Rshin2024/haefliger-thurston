import PlaceInitialMaps

/-!
# The value of the geometrically placed initial single-slot chain

Use the linear formula on the fitting region. The region comparison
and the global linear extension give equality of homomorphisms on
the full source, without removing any exceptional slots.
-/

noncomputable section
namespace HaefligerThurston.Placement.Linear.Initial
open Rapid ThinArray AffinePlot Set Real Filter Metric Refinement

variable {I D P : Type} [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {a b : Weight I} {n p : ℕ}

lemma single_growth (a : Weight I) : Assembly.Rates.Growth id a.val := by
  refine ⟨1,0,zero_le_one,le_rfl,?_⟩
  intro u i t _ h
  rw [zero_mul,exp_zero,one_mul]
  exact_mod_cast Finset.card_le_one.mpr (fun j hj k hk => (h j hj).1.trans (h k hk).1.symm)

namespace Scales

variable (s : Scales a b)

def rows : Rows a I where
  owner := id
  L := s.L.val
  D := s.D
  low := s.L.nonneg
  mid := s.D_nonneg
  floor := s.L_le
  cap := s.cap
  growth := single_growth _

lemma reserve : Set.InjOn s.rows.owner univ := fun _ _ _ _ e => e

def zeroPlan := s.rows.plan s.reserve

lemma suitable : s.zeroPlan.Suitable a := s.rows.suitable s.reserve

def numbered : Numbered s.zeroPlan := s.rows.numbered s.reserve

lemma zero_address (i : I) : s.zeroPlan.q i = 0 := by
  change (s.rows.number univ i:ℝ) = 0
  rw [s.rows.reserved (mem_univ i),Nat.cast_zero]

def reader (D P : Type) [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P] :=
  simultaneousReader (D:=D) (P:=P) (w:=s.L) s.suitable rfl

lemma read_initial {K : ℝ} (hk : 1 ≤ K) (σ : Resident s.zeroPlan a D P K n) :
    (s.reader D P).read hk σ = (s.restore D P).f σ.family := by
  apply Simplex.ext
  intro i
  apply Plot.ext
  intro t
  let x := σ.sample s.suitable t
  have h : ∀ j, s.zeroPlan.owner j = s.zeroPlan.owner i → j ≠ i → x.val j = 1 :=
    fun j e ne => (ne e).elim
  have e : s.zeroPlan.gather hk x i =
      linearChange (scaling D P (-(s.total i))) (x.val i) := by
    have u := Plan.lone hk x i h
    rw [Plan.image,s.zero_address] at u
    exact u.trans (zero_transform (s.D_nonneg i) (s.zeroPlan.small i) (x.property.2 i))
  exact congrArg (linearChange (regroup D P)) e

lemma linear_initial {z : (family a ℝ (D × P)).A}
    (hz : z ∈ (region a (D × P) s.zeroPlan.radius).fit n) :
    (s.reader D P).linear z = (s.restore D P).linear z := by
  apply eq_of_span _ hz
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨K,hK,σ,rfl⟩ := resident_exists (B:=s.zeroPlan) hx
  rw [Reader.linear_red,Model.Map.linear_red,Reader.value_eq _ hK σ hx,s.read_initial]

theorem zero_value (low : Lower a ℝ (D × P) (p+1)) (z : (family a ℝ (D × P)).complex.H (p+1)) :
    (simultaneousPacking (w:=s.L) s.suitable rfl low).value
        ((slots a ℝ (D × P)).project.map (p+1) z) =
      (s.restore D P).chain.map (p+1) z := by
  let V := region a (D × P) s.zeroPlan.radius
  let K := simultaneousPacking (w:=s.L) s.suitable rfl low
  obtain ⟨x,rfl⟩ := V.onto (repairable (plan_window s.suitable) _ p) z
  obtain ⟨v,rfl⟩ := V.C.cls_surj _ x
  simp only [Assembly.ChainMap.map_cls]
  refine (K.fitting_cycle v).trans ?_
  exact congrArg ((family b (ℝ × D) P).complex.cls (p+1))
    (Subtype.ext (s.linear_initial v.property.1))

theorem canonical (low : Below (D × P) (p+1)) (z : (family a ℝ (D × P)).complex.H (p+1)) :
    s.rows.simultaneousValue (w:=s.L) rfl low ((slots a ℝ (D × P)).project.map (p+1) z) =
      (s.restore D P).chain.map (p+1) z :=
  (s.rows.simultaneous_any s.suitable s.numbered rfl (w:=s.L) rfl rfl rfl s.fast low _).symm.trans
    (s.zero_value (low I a) z)

theorem initial_class (low : Below (D × P) (p+1))
    (z : (family a (ℝ × D) P).complex.H (p+1)) :
    s.rows.simultaneousValue (w:=s.L) rfl low
        ((slots a ℝ (D × P)).project.map (p+1) ((s.release D P).chain.map (p+1) z)) =
      (weightInclusion s.dominates (ℝ × D) P).chain.map (p+1) z :=
  (s.canonical low _).trans (s.restore_release_class z)

end Scales
end HaefligerThurston.Placement.Linear.Initial
