import HigherRealTorusTests
import HigherRealTorusCollect

/-!
# A simultaneous readout for one pass of the actual tower

We work at time σ². The input threshold is σ^(2(d+1)), where the
initial exponent d was chosen before the requested accuracy. Every
test is on the actual group and its selected short lifts.
-/

noncomputable section
namespace HaefligerThurston.TorusCalc
open Filter Fourier Fourier.Tower Prefix.Phase Prelim

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q N n P : ℕ}
  (S : TorusJets.Schedule (standard ι) q)

def readAll (hN : S.d 0 < N) (e : Env) (j : ℕ) : Read (S.tower hN) (Actual ι) j :=
  read (S.level hN j) N e

set_option maxHeartbeats 650000 in
theorem verified (hN : S.d 0 < N) (L : (S.tower hN).Filled q)
    (n h : ℕ) (hp : P < 2*N) :
    ∀ᶠ e in request, Tests L (readAll S hN e (n+1)) (readAll S hN e n)
      (entry ι (S.d 0) e) (goal ι h e) (tight ι (S.d 0) e) (aim ι h P e) := by
  have hn : N ≤ (S.level hN (n+1)).N := S.upper_min _ _
  have ht : (S.level hN (n+1)).N ≤ (S.precision hN).T := (S.ladder hN).high _
  refine collect (n:=n) L (fun e => readAll S hN e (n+1)) (fun e => readAll S hN e n)
    (entry ι (S.d 0)) (goal ι h) (tight ι (S.d 0)) (aim ι h P) ?_ ?_ ?_ ?_ ?_
  · intro a
    exact test_scope (ι:=ι) (B:=S.level hN (n+1)) N h a
  · exact test_start (ι:=ι) (B:=S.level hN (n+1)) h (n+1) hn ht hp
  · intro a j
    exact test_product (ι:=ι) (B:=S.level hN (n+1)) h hn hp a j
  · intro a s
    exact test_earlier (ι:=ι) h ((S.ladder hN).next n) hn ht hp a s
  · intro a
    exact test_pair (ι:=ι) (B:=S.level hN n) h hp a

theorem offer (n h P : ℕ) : Pass.Offer S n h P := by
  let N := S.d 0 + P + 1
  have hN : S.d 0 < N := by unfold N;omega
  obtain ⟨L⟩ := S.templates hN
  have hv := verified S hN L n h (by unfold N;omega : P < 2*N)
  obtain ⟨u,hu⟩ := hv
  let K := fun r => max 1 (u.K r)
  have hk (r) : 1 ≤ K r := le_max_left _ _
  refine ⟨N,hN,L,u.k,u.Q,u.C,u.r,K,u.δ,hk,u.pos,?_⟩
  intro σ hσ hs hd r₀ hr M hM
  let e : Env := ⟨u.k,u.Q,u.C,r₀,K,M,σ,hk,hM,hσ,hs⟩
  have he : Meets u e := ⟨le_rfl,le_rfl,le_rfl,hr,fun _ => le_max_right _ _,hd⟩
  exact ⟨readAll S hN e,hu e he⟩

theorem readout : Pass.Readout S := fun n _ h P => offer S n h P

theorem all_passes (ι : Type) [Fintype ι] [DecidableEq ι] (q : ℕ) (hq : q ≤ Fintype.card ι) :
    ∃ S : TorusJets.Schedule (standard ι) q, Pass.Readout S := by
  obtain ⟨S,_⟩ := TorusJets.universal_templates (standard ι) q hq
  exact ⟨S,readout S⟩

end HaefligerThurston.TorusCalc
