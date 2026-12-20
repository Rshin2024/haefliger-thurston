import FourierSlotVanishing
/-!
# The critical-degree operator is natural in all sheet quotients if one sheet vanishes
-/
noncomputable section
namespace HaefligerThurston.Fourier.Slot
open Filter Real Smooth AffinePlot AffinePlot.Sheets Prefix.Phase
open scoped Classical Topology ContDiff RealInnerProductSpace
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open ThinArray.Slit.Analysis
variable {ι : Type} [Fintype ι] {n r m k b : ℕ}
    {A B C : ℕ→ℝ} {d δ ε ρ : ℝ}
    {x y : Point n→Equiv.Perm (Space ι)}

namespace Rect
namespace Natural
open Tail Tail.Bar Tail.AW Tail.Chart
open HaefligerThurston.Refinement
variable {E K Q E' Q' : Type} [Group E] [Group K] [Group Q] [Group E'] [Group Q']
    {U : Tail.Chart E K Q} {V : Tail.Chart E' K Q'}
    {H : Tail.Bar K →+ Tail.Bar K} {p : ℕ}


lemma residue (f : U.Square V) (P : Partial H p)
    {z : Tail.Bar (K × Q)} (hz : z∈grade _ p) (e : push f.prodMap z=0) :
    transfer Q (remnant H) z=0 := by
  apply f.detect_level_one (error_bottom P hz)
  have t : push f.prodMap (transfer Q (remnant H) z) =
      transfer Q' (remnant H) (push f.prodMap z) :=
    transfer_natural _ f.base _
  rw [t,e,map_zero]

lemma lower (f : U.Square V) (P : Partial H p)
    {z : Tail.Bar (K × Q)} (hz : z ∈ chains (base K Q).ker p) (dz : U.twisted z = 0)
    (hl : z∈level (second K Q) (r+1)) (e : push f.prodMap z=0) :
    U.rest H p z ∈ level (second K Q) r := by
  have q := U.correction_twisted P.raises hz.1 hz.2
  rw [residue f P hz.1 e,dz,map_zero,add_zero,add_zero] at q
  have t : U.rest H p z =
      - correction Q (p+1) H (U.delta z) - U.delta (correction Q (p+1) H z) := by
    rw [rest_apply]
    exact sub_eq_iff_eq_add.mpr (q.trans (by abel))
  rw [t]
  exact AddSubgroup.sub_mem _ (AddSubgroup.neg_mem _ (correction_level _ _ (U.delta_lower hl)))
    (U.delta_lower (correction_level _ _ hl))

lemma step (f : U.Square V) (P : Partial H p)
    {z : Tail.Bar (K × Q)} (hz : z ∈ chains (base K Q).ker p) (dz : U.twisted z = 0)
    (hl : z∈level (second K Q) r) (e : push f.prodMap z=0) :
    U.iterateFill H p r z ∈ chains (base K Q).ker (p+1) ∧
      U.twisted (U.iterateFill H p r z) = z := by
  induction r generalizing z with
  | zero =>
    rw [level_zero,AddSubgroup.mem_bot] at hl
    simp [hl]
  | succ r ih =>
    have q : push f.prodMap (U.rest H p z)=0 := by rw [f.push_rest,e,map_zero]
    obtain ⟨a,b⟩ := ih (U.rest_chains P.raises hz) (U.rest_closed dz) (lower f P hz dz hl e) q
    rw [iterateFill_succ,map_add,b]
    exact ⟨AddSubgroup.add_mem _ ⟨correction_grade P.raises _ hz.1,correction_base P.raises _ hz.2⟩ a,
      by rw [rest_apply,add_sub_cancel]⟩

theorem solve (f : U.Square V) (P : Partial H p)
    {z : Tail.Bar E} (hz : z∈grade E p) (hs : push U.p z=0)
    (dz : diff E z=0) (e : push f.top z=0) :
    U.solve H p z∈grade E (p+1) ∧ push U.p (U.solve H p z)=0 ∧ diff E (U.solve H p z)=z := by
  have g : U.encode z ∈ chains (base K Q).ker p :=
    ⟨U.encode_grade hz,AddMonoidHom.mem_ker.mpr (by rw [base_encode,hs])⟩
  obtain ⟨w,q⟩ := step f P g (by rw [←encode_diff,dz,map_zero]) (grade_level _ g.1)
    (by rw [f.push_encode,e,map_zero])
  rw [solve_apply]
  exact ⟨U.decode_grade w.1,by rw [decode_base];exact w.2,
    by rw [←decode_twisted,q,decode_encode]⟩

end Natural
end Rect

end HaefligerThurston.Fourier.Slot
