import FourierAgeRepair
/-!
# Charging the initial prescriptions and the adjusted rows
-/
noncomputable section
namespace HaefligerThurston.Fourier.Tower.Age
open Finsupp hiding some
open Wall Wall.Tuples Wall.Tuples.Bridge Wall.Tuples.Bridge.Scale
open HaefligerThurston.Refinement HaefligerThurston.Refinement.Tuples
open Wall.Tuples.Tensor Wall.Tuples.Relative

variable {G I J : Type} [Group G] {R : Scale G} {D k l₀ n m p r v : ℕ}
  {s t i : I} {j : J} {h : I → ℕ} {l : J → ℕ}
  {x : Col I G} {y : Col J G} {w : Col (I × J) G} {a : G} {U : Set G}
  {S : Tags I} {V : Tags J} {τ : I → Bool} {η : J → Bool}
  {X : Matrix (shape G) h} {Y : Matrix (shape G) l} {W : Acyclic Y}
  {g : I × J → Col (I × J) G} {u : Pin (I × J) G}

namespace Rule
variable {B : Rule R I D}

lemma inserted (j : J) (hx : x ∈ B.allowed id s k) :
    insertAt j x ∈ B.allowed Prod.fst s k := by
  apply pin_mem
  intro t ht
  rw [atomOf,insert_single]
  exact full_single (fun _ => full_mem hx ht)

lemma leading (u : R.batch V l η k true n y) (d : k≤D) :
    col i y ∈ B.allowed Prod.fst i k := by
  apply Terms.mem u ((B.allowed Prod.fst i k).comap (col i))
  rintro _ ⟨j,_,m,_,⟨A,hg,w,hw,hf,rfl⟩,_,rfl⟩
  rw [AddSubgroup.mem_comap,col_single]
  exact full_single (fun _ a ha => B.fresh d (hg.localize rfl a (hf a ha)) i)

variable {b' : Mark Y} {A : Contraction b'}
    (localA : R.Local A V p) (hasRoom : R.Room p)
    (oldRows : R.Rows S h (fun _ => false) X.row p 0)
    (oldPay : B.Rows id S h X.row p 0)

include localA hasRoom oldPay

lemma trial :
    B.Rows Prod.fst (joint S (united V)) (ht h (rank l)) (Acyclic.trial (coneMatrix b') X none)
      p (correctionCost p) := by
  rintro k ⟨i,_|j⟩ e ⟨a,c⟩ d
  · rw [Acyclic.trial_keeps]
    have z := oldPay k i (by simpa [ht,rank] using e) a (by omega)
    exact B.weaken (by omega : k+0 ≤ k+correctionCost p) (inserted _ z)
  · change h i+(l j+1) ≤ p at e
    rw [Acyclic.trial,ite_eq_right (by simp)]
    have x := (localA.sweep hasRoom).row (k:=k) (j:=some j)
      (show rank l (some j) ≤ p by rw [rank];omega) c
    exact sign_mem _ (leading x d)

include oldRows

theorem adjusted {g : I × Option J → Col (I × Option J) G}
    (w : Acyclic.Valid (coneMatrix b') h g r) (q : Keeps none X g)
    (t : R.prescription S V h l g p v)
    (b : B.Rows Prod.fst (joint S (united V)) (ht h (rank l)) g p v) :
    B.Rows Prod.fst (joint S (united V)) (ht h (rank l))
      ((localData A).adjusted X none g) p (updated p v) := by
  intro k a e ha hd
  have step : k+correctionCost p ≤ k+updated p v := by unfold updated;omega
  have d := trial localA hasRoom oldPay k a e ha (step.trans hd)
  rcases a with ⟨i,_|j⟩
  · rw [(localData A).adjusted_keeps (show rank l none=0 from rfl) q i]
    rw [Acyclic.trial_keeps _ _ _ i] at d
    exact B.weaken step d
  · have c := unrestricted (localA.trial hasRoom oldRows k (i,some j) e ha)
    by_cases i0 : h i=0
    · rw [Acyclic.adjusted,show old h (i,some j)=0 from i0,Acyclic.repair,sub_zero]
      exact B.weaken step d
    have y := t.many_d w.dec c hasRoom (by omega)
    have v' : h i+(l j+1) ≤ p := e
    have hp := Nat.mul_le_mul_left (advance (correctionCost p) v+1) (show h i ≤ p by omega)
    have pd : k+correctionCost p+v+3+(advance (correctionCost p) v+1)*h i≤k+updated p v := by
      unfold updated;omega
    have g' := b.differential c d (by omega) (by omega)
    have z := repair (localA.sweep hasRoom) t hasRoom w.dec b y
      (show ht h (rank l) (i,some j)-1-1 < p by dsimp [ht,rank];omega)
      g' (pd.trans hd)
    rw [Acyclic.adjusted]
    exact AddSubgroup.sub_mem _ (B.weaken step d) (B.weaken pd z)

end Rule
end HaefligerThurston.Fourier.Tower.Age
