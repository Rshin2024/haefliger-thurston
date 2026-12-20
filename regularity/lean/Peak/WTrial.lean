import Peak.WGram
import Peak.WEnergy
import Peak.WChoose
import Peak.LMasks
import Peak.QTied
import Peak.RRule

/-! # Simultaneous finite tests for every finite family of uniform actors -/
noncomputable section
namespace Peak.WSeq
open Filter Metric MeasureTheory

variable {d : Shape} {x : E d} {r δ β a L μ : ℝ}
    (S : WSeq x r δ β a L) {ι : Type} [Fintype ι] {A : ι → Maps d}

theorem packet_ok (ha : 0 < a) (hL : 1 ≤ L) (W : Masks A S.N S.G μ)
    {e : ι} (he : A e = 1) (hA : ∀ j, uniformD (A j)) :
    TestOK S.f A e μ (cost d a) (S.packet W) where
  mass := W.mass
  nonneg l m := (S.data m).mass_nonneg (fun k _ => W.nonneg l m k)
  bound l := ⟨volume.real (closedBall x r) * a^2,fun m =>
    (le_abs_self _).trans ((S.data m).mass_bound (r_slow_cont (W.slow l) m)
      (fun k _ => (W.slow l).bound m k))⟩
  pos := W.pos
  le := W.le
  idem := W.idem
  regular := S.packet_regular W hA
  witness := S.packet_witness W
  first := S.packet_first ha W hA he
  second := S.packet_second ha W hA
  quadratic := S.packet_quadratic ha W hA
  cross := S.packet_cross W hA
  tie := S.packet_tie (Q.tied d) ha hL W hA
  hit := S.packet_hit W hA he
  miss := S.packet_miss W hA he
  weak := S.packet_weak probeRule W hL hA
  rule := S.packet_rule probeRule W he hL hA

theorem trial (hβ : 0 < β) (ha : 0 < a) (hL : 1 ≤ L) : Trial S.f := by
  refine ⟨a^2 * β / (4*(d.p:ℝ)),cost d a,?_,cost_one ha,?_⟩
  · have hp : 0 < (d.p : ℝ) := Nat.cast_pos.mpr (by have := d.hp; omega)
    positivity
  intro ι inst A e he hA
  obtain ⟨W⟩ := masks_exists A hA S.N S.hN S.G hL S.grid
  exact ⟨W.L,W.fin,S.packet W,S.packet_ok ha hL W he hA⟩

theorem experiment (hβ : 0 < β) (ha : 0 < a) (hL : 1 ≤ L) : Experiment S.f :=
  fun σ hσ => (S.subseq σ hσ).trial hβ ha hL

end Peak.WSeq
