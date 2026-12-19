import PathsCarrierGrowth

/-! Uniform serial ranges and charge comparison for each position
on an arbitrary label of the fixed carrier. -/

noncomputable section
namespace HaefligerThurston.Paths
open Fourier Fourier.Tower Smooth Sheets Filter Real Assembly.Rates
open Refinement Refinement.Tuples
open scoped Classical Diagram

variable {ι J I : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
  {b : Bootstrap.Parameters} {Q : Round.Plan ι b} {τ : Trace Q J}
  {L : Tower.Levels τ.family} {t m a : ℕ} {R : Gauge.Rates}

namespace Run
variable {ν : J} {x : Normal (Actual ι)} {Z : Run τ L ν t R m a x}
  {q : Z.Key} {p : Pos.Address}

def radius (ι : Type) [Fintype ι] (n : ℕ) := span n + Launch.radius ι n

def maxSerial (τ : Trace Q J) (L : Tower.Levels τ.family) (m a : ℕ) (ν : J) (k : ℕ) :=
  Light.ceiling (fun q => Count.total τ L m a q.1 q.2) (ν,k+Launch.radius ι Q.d)

lemma serial_cost (τ : Trace Q J) (L : Tower.Levels τ.family) (m a : ℕ) :
    Subcost L (maxSerial τ L m a) :=
  (Count.total_price τ L m a).ceiling.later _

lemma Active.at_position (e : Z.Active q) (u : Z.touch q p) :
    Near (Launch.radius ι Q.d) (Z.level q) p.1 ∧ p.2≤maxSerial τ L m a ν p.1 := by
  rcases e with rfl|g
  · have y : p=(0,0) := List.mem_singleton.mp u
    rw [y,Z.level_start]
    exact ⟨Near.self _ _,Nat.zero_le _⟩
  let w : Z.Slot := ⟨Z.level q,q,(Z.lift.used_iff _ _).mpr g⟩
  have h := w.valid.serials p u
  exact ⟨h.1,h.2.trans (Finset.le_sup (f:=Count.total τ L m a ν)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le h.1.1)))⟩

lemma at_position (e : q∈Z.carrier) (u : Z.touch q p) :
    Near (radius ι Q.d) (Z.level q) p.1 ∧ p.2≤maxSerial τ L m a ν p.1 := by
  obtain ⟨z,a,h⟩ := e
  obtain ⟨_,b,c⟩ := descendant a.eligible h
  have x := a.at_position (b.subset u)
  exact ⟨c.symm.join x.1,x.2⟩

end Run

namespace Batch
variable (B : Batch τ L t R m a I)

abbrev Place := {v : I × Pos.Address // v.2.2 ≤ Run.maxSerial τ L m a (B.outer v.1) v.2.1}

def rowOf (v : B.Place) : Row J := (B.outer v.val.1,v.val.2.1)

def placeOf (i : I) (p : Pos.Address)
    (b : p.2 ≤ Run.maxSerial τ L m a (B.outer i) p.1) : B.Place := ⟨(i,p),b⟩

def zero (i : I) := B.placeOf i (0,0) (Nat.zero_le _)

def touches (u : B.Station) (v : B.Place) := B.use u v.val

def first (u : B.Station) : B.Place :=
  let w := (Run.member_eligible u.2.property).live.1
  let p := u.2.val.1.head w
  B.placeOf u.1 p (Run.at_position u.2.property (List.head_mem w)).2

lemma touches_first (u : B.Station) : B.touches u (B.first u) :=
  ⟨rfl,List.head_mem _⟩

theorem local_incidence : Assembly.Incidence B.touches Set.univ (Run.multiplicity ι Q.d m) :=
  fun p => B.incidence p.val

lemma place_ext {v w : B.Place} (a : B.rowOf v=B.rowOf w) (h : v.val.2.2=w.val.2.2) :
    v=w :=
  Subtype.ext (Prod.ext (B.injective (Prod.mk.inj a).1) (Prod.ext (Prod.mk.inj a).2 h))

lemma finite_places : Tendsto B.rowOf cofinite cofinite := by
  apply Tendsto.cofinite_of_finite_preimage_singleton
  intro q
  let S := Finset.range (Run.maxSerial τ L m a q.1 q.2+1)
  have h : Set.InjOn (fun v : B.Place => v.val.2.2) (B.rowOf ⁻¹' {q}) :=
    fun _ a _ b e => B.place_ext ((show _=q from a).trans (show _=q from b).symm) e
  refine Set.Finite.of_finite_image (S.finite_toSet.subset ?_) h
  rintro _ ⟨v,hv,rfl⟩
  have b : B.rowOf v=q := hv
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le (by rw [←b];exact v.property))

def placeWeight := (Weight.weight L (growth Q)).pull B.rowOf B.finite_places

lemma serial_bound : Cost B.placeWeight.val (fun v => (v.val.2.2 : ℝ)) :=
  ((show Cost (Weight.val L) _ from Run.serial_cost τ L m a).copy B.rowOf).smaller
    (fun v => Nat.cast_le.mpr v.property)

def factor (Q : Round.Plan ι b) := Weight.factor b ^ Run.radius ι Q.d

lemma comparable {u : B.Station} {v : B.Place} (w : B.touches u v) :
    B.packet.weight.val u ≤ factor Q * B.placeWeight.val v ∧
      B.placeWeight.val v ≤ factor Q * B.packet.weight.val u := by
  obtain ⟨i,q,h⟩ := u
  obtain ⟨⟨j,p⟩,b⟩ := v
  obtain ⟨e,g⟩ := w
  change i=j at e
  subst j
  have y := (Run.at_position h (p:=p) g).1
  exact ⟨Weight.relate L y.1,Weight.relate L y.2⟩

end Batch
end HaefligerThurston.Paths
