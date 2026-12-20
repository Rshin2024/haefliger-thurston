import FourierPassLow
/-!
# From normalized current entries to the first template cloud and all old actors
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Pass
open Smooth Prefix Prefix.Phase Prefix.Torus AffinePlot.Sheets Real Filter
open scoped ContDiff Topology

variable {ι : Type} [Fintype ι] {q p n i j k l s m P Q L d r r₀ : ℕ}
  {b : Phase.Frame ι} {T t H A B C ε δ : ℝ} {g h : Lifts ι}
  {f : Torus.Field ι} {M K : ℕ→ℝ}

open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Tensor
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Paired
open scoped Classical
variable [DecidableEq ι] [Nonempty ι] {α : Bootstrap.Parameters}
  {Q₀ : Round.Plan ι α}
  {seed : Bootstrap.Seed α (Round.Frame ι)} {st : Bootstrap.Stage (Round.Frame ι)}
  {S : TorusJets.Schedule b Q₀.d} {u : Route S Q₀.precision}

namespace Fits
variable (w : Fits u) (start : Q₀.Start seed) (hz : m=0 → st=seed.start)
  (v : Q₀.live seed m st) (ok : (seed.view st).Ready m)

lemma minimum (w : Fits u) : u.ceiling ≤ α.r₀ :=
  w.levels.trans (Q₀.budget.incoming.1.trans (Nat.sub_le _ _))

include w start hz v ok

lemma row {i : st.payload.index} (hi : i∈st.payload.kept)
    {q : Pin st.payload.index (Actual ι)} (hq : q∈(pack (st.payload.X.row i)).support) :
    Good (now seed m) (base S Q₀.d) u.ceiling α.r₀ (allowance st) q.2.val := by
  intro a ha b hb
  have ax : Mix.pick a∈st.payload.actors := ⟨i,hi,q,hq,a,ha,rfl⟩
  have bx : Mix.pick b∈st.payload.actors := ⟨i,hi,q,hq,b,hb,rfl⟩
  have ab : Mix.quotient a b∈st.payload.small := Or.inl ⟨i,hi,q,hq,a,ha,b,hb,rfl⟩
  have sm := v.chart start.budget
  have he := Mix.threshold_le Q₀.z Q₀.D
  have low := w.motion start hz v ok ab (Route.large (u:=u))
  exact ⟨v.data.projects i hi q hq a ha,v.data.projects i hi q hq b hb,
    ⟨(sm _ ax).trans he,(sm _ bx).trans he⟩,Initial.ratio_near low,
    fun _ er => ⟨w.actor start hz v ok ax er,w.actor start hz v ok bx er⟩,
    fun r hr => ⟨(v.high _ (Or.inl ax) r hr).trans (le_add_of_nonneg_left zero_le_one),
      (v.high _ (Or.inl bx) r hr).trans (le_add_of_nonneg_left zero_le_one)⟩⟩

lemma token {a : Actual ι} {g : Lifts ι} (ha : (torus ι).ρ g=a) (hg : g∈st.payload.small)
    (h : u.Clock (now seed m)) :
    a∈u.inputs (now seed m) α.r₀ (allowance st) Q₀.d := by
  have he := w.motion start hz v ok hg u.initial_height
  have h₀ : 1≤base S Q₀.d := (by norm_num : 1≤4).trans (base_ge _ _)
  have hl : SmallLift g := fun x => ((Tame.size g _ x).value).trans (he.trans
    ((pow_le_of_le_one h.pos.le (Row.simple h.small) (by omega)).trans h.small))
  have hq : Mix.pick a=g := (torus ι).selected_eq hl ha
  unfold Route.inputs cloud
  simp only [Set.mem_ofPred_eq,hq]
  exact ⟨ha,he,fun r hr => (v.high _ (Or.inr hg) r hr).trans
    ((le_add_of_nonneg_left zero_le_one).trans
      ((u.prices _).large h.pos (Row.simple h.small) (allowance_ge st) _))⟩

theorem enter (h : u.Clock (now seed m)) :
    Terms (Prelim.Lower st.payload.h (↑st.payload.kept) Q₀.d Q₀.d
      (u.inputs (now seed m) α.r₀ (allowance st) Q₀.d)) st.payload.width st.payload.chain := by
  rw [←mul_one st.payload.width]
  apply active_map (Round.literal_pure _ _ _ _ _) v.terms (AddMonoidHom.id _)
  intro y hy a
  obtain ⟨i₀,i₁,hw,hl,_⟩ := Round.Literal.read a
  refine Terms.single ⟨_,i₀,i₁,y.2.val.length-1,simplex y.2.val,by omega,
    ⟨_,by omega,?_,rfl⟩,rfl⟩
  intro b hb c hc
  have f : Mix.quotient b c∈st.payload.small :=
    Or.inr (Or.inr ⟨y,hy,b,hb,c,hc,rfl⟩)
  exact w.token start hz v ok (by rw [Mix.quotient,map_mul,map_inv,v.projects y hy _ hb,
    v.projects y hy _ hc]) f h

end Fits

end HaefligerThurston.Fourier.Tower.Pass
