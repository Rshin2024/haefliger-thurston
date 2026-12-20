import Range.RApplication
import Range.GFinal
import Range.PResult

/-! # The mixed evaluation on the finite system of face shapes

The local mixed terms vanish through total degree p, with the full
differential identity also in degree p+1. A cycle concentrated in a
single atom retains exactly the original value at the vertex. -/
noncomputable section
namespace HTRange.R
open FiniteTransport

variable {p n r B : ℕ}

/-- Any single atom can be read at an original vertex. This uses no
constancy hypothesis on the chart family for any longer flag. -/
theorem descent_all (hr : 1 ≤ r) (hB : 0 < B) (D : Geo.ArrowData p n r B)
    {W : Shape p B → Set (Set (E n))}
    (A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())) (M : Marks)
    (hp : p < n) (low : Lower n r p) :
    ∃ V : Descent (system hr hB D A M),
      ∀ (s : Shape p B) {m} {x : (Z n r M (D.K s)).A} (a : A.ι s),
        x ∈ (Z n r M (D.K s)).grade m →
        ((A.P s).keep r M {a}).linear x = x →
        V.U (Flag.point s) x = (zIncl n r M (Set.subset_univ (D.K s))).linear x := by
  obtain ⟨ρ,hρ,⟨L⟩⟩ := Geo.local_exists D A hr hp
  let T := atlas hr hB D A M low L
  obtain ⟨U,hU⟩ := T.carrier.correct (evaluation L M hr hB low)
  refine ⟨(T.ambient hU).descent hρ, ?_⟩
  intro s m x a hx ha
  let c := NativeEval.cornerCell (Flag.point s) hρ.le
  rw [(T.ambient hU).descent_point hρ (Flag.point s)]
  exact (T.ambient_single hU c a hx ha).trans (reading_univ L M hr c rfl hx)

/-- The signed descent in the target degree p. -/
theorem descent (hr : 1 ≤ r) (hB : 0 < B) (D : Geo.ArrowData p n r B)
    {W : Shape p B → Set (Set (E n))}
    (A : AtomSystem D.K W (fun {_ _} a => (D.chart a).f ())) (M : Marks)
    (hp : p < n) (low : Lower n r p) :
    ∃ V : Descent (system hr hB D A M),
      ∀ (s : Shape p B) {x : (Z n r M (D.K s)).A} (a : A.ι s),
        x ∈ (Z n r M (D.K s)).grade p →
        ((A.P s).keep r M {a}).linear x = x →
        V.U (Flag.point s) x = (zIncl n r M (Set.subset_univ (D.K s))).linear x := by
  obtain ⟨V,h⟩ := descent_all hr hB D A M hp low
  exact ⟨V,fun s _ a hx ha => h s a hx ha⟩

#print axioms descent

end HTRange.R
