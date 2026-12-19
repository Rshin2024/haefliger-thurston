import HigherRealLaurentEval

/-! Weighted Laurent comparison for arbitrary nested differential ideals
in an algebra with commuting coordinate derivations and plateaus. -/

noncomputable section
namespace HaefligerThurston.WeightedJets
open Module LaurentPolynomial Pinned
open WeightedCE hiding act

variable {A R : Type} [CommRing A] [Algebra ℚ A] [DecidableEq R] [Fintype R]
    (B : Chart R A) (I : Ideal A)

def put : (R → supported I) →ₗ[ℚ] Total B :=
  (assemble B).comp ((supported I).subtype.compLeft R)

def get : Total B →ₗ[ℚ] R → supported I :=
  ((retract I).compLeft R).comp (entries B)

lemma put_entries (x : R → supported I) : entries B (put B I x) = fun i => (x i).val :=
  entries_assemble _ _

lemma put_land (x : R → supported I) : put B I x ∈ localFields B I := by
  intro a
  rw [put_entries]
  exact (x a).property

lemma get_put (x : R → supported I) : get B I (put B I x) = x := by
  funext a
  apply Subtype.ext
  change (retract I (entries B (put B I x) a)).val = _
  rw [put_entries]
  exact retract_fixed I (x a).property

lemma put_get (v : Total B) (hv : v ∈ localFields B I) : put B I (get B I v) = v := by
  apply entries_injective B
  rw [put_entries]
  exact funext fun a => retract_fixed I (hv a)

variable {I}

def graph (h : Jets.Stable B I) (b : ℤ) : Graph (Positive R ℚ) (localFields B I) where
  eval := (assemble B).comp (evaluated B b)
  lie f g := by rw [LinearMap.comp_apply,evaluated_lie,assemble_lie];rfl
  closed := local_stable B h

def data (h : Jets.Stable B I) : ScalarData (weights B) (localFields B I) R (supported I) where
  graph := graph B h
  positive b hb f := current_lower B b hb f
  W := system h
  put := put B I
  get := get B I
  land := put_land _ _
  left := get_put _ _
  right := put_get _ _
  mixed b f x := by
    apply entries_injective B
    change entries B ⁅assemble B (evaluated B b f),put B I x⁆ = _
    rw [entries_lie,entries_assemble,put_entries,put_entries,mixed B b h f x]
  filt := levels I
  control := control h
  encode _ _ _ _ hx a := retract_lower I (entries_lower B hx a)
  decode _ _ _ x hx := assemble_lower B (x:=fun a => (x a).val) (fun a => hx a)

variable {T : Type} [LinearOrder T] [DenselyOrdered T]
    (F : T → Ideal A) (hs : ∀ s, Jets.Stable B (F s))
    (hp : ∀ a b, a < b → Jets.Plateau (F a) (F b))

include hs hp in
theorem charts (s t : T) (hst : s<t) :
    ∃ stop, s<stop ∧ ∃ O,
      Corridor (weights B) (fun a => localFields B (F a)) stop t O ∧
      Nonempty (ScalarChart (weights B) (localFields B (F s)) O (localFields B (F t)) R) := by
  obtain ⟨u,hu,hut⟩ := exists_between hst
  refine ⟨u,hu,_,corridor B F hs hp hut,?_⟩
  exact ⟨(data B (hs s)).chart (cutoff B (hs s) (hs u) (hp s u hu).sub (hp u t hut))⟩

include hs hp in
theorem contract (s t : T) (hst : s<t) :
    UniformLocal (weights B) (localFields B (F s)) (localFields B (F t)) (Fintype.card R) :=
  scalar_contraction (charts B F hs hp) s t hst

include hs hp in
theorem compare (s t : T) (hst : s<t) :
    ∃ K : ℤ, 1 ≤ K ∧ ∀ b : ℤ, 1 ≤ b → ∀ a N U : ℤ, (K+1)*b ≤ a →
      ∀ k : ℕ, 1 ≤ k → k ≤ Fintype.card R → ((k : ℤ)*(U-1)<N ∨ U+K*b ≤ N) →
      ∀ z ∈ (weights B).interval (localFields B (F s)) a N k, (weights B).bd N z = 0 →
        ∃ y ∈ (weights B).interval (localFields B (F t)) b U (k+1),
            (weights B).bd U y = (weights B).cut U z :=
  scalar_comparison (charts B F hs hp) (fun _ => respects B _) s t hst

end HaefligerThurston.WeightedJets
