import FirstOrder.GPositioned
import FirstOrder.RConnect
import FirstOrder.RGrade
import FirstOrder.RLift
import FirstOrder.PReduce

/-! Integral reduction for order-one arrays. The input is a single
simultaneous cycle. Each color on the right of the resulting finite
relation uses the same genuine cycle at its two endpoint injections. -/
noncomputable section
namespace HTFirst

theorem reduction {n p : ℕ} {I : Type} [Countable I]
    (_hn : 0 < n) (hp : 0 < p) (low : Lower n p)
    (z : (X n I).complex.cycles p) : Nonempty (Relation n p I z) := by
  obtain ⟨r,d,m,y,hy,h⟩ := Time.positioned (p := p) z.val z.property.1 z.property.2
  obtain ⟨D,hd,hr⟩ := R.horizontal hy
  obtain ⟨v,hv,u,hu,he⟩ := D.reduce (R.lower (I := I) low)
    (R.level_degree hy) (R.level_homogeneous hd) (fun j _ => R.equation hy h hd hr j)
  exact R.r_lift low hp z D hd hr ⟨u,hu⟩ v hv ((R.start_eval z).trans he)

#print axioms reduction

end HTFirst
