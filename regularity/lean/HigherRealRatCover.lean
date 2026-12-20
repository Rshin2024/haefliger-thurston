import HigherRealRatCyclic

/-!
# A countable exhaustion by cyclic subgroups

Primitives on successive cyclic subgroups can be corrected to agree
on the preceding subgroup. One only needs to extend a cochain, so
recentering suffices. The length-zero case is separated explicitly.
-/

noncomputable section
namespace HaefligerThurston.RationalCE.Motion
open Homogeneous Filter

variable {G A : Type} [Group G] [AddCommGroup A] [Module ℚ A] {n : ℕ}
  {T : Motion G A}

def Power (g x : G) := ∃ k : ℤ, g^k = x

lemma move_power {f : C G A n} {g x : G} (h : T.move g f = f) (hp : Power g x) :
    T.move x f = f := by
  obtain ⟨k,rfl⟩ := hp
  induction k using Int.inductionOn' (b:=0) with
  | zero => rw [zpow_zero,T.move_one]
  | succ k _ i => rw [zpow_add,zpow_one,← T.move_mul,i,h]
  | pred k _ i => rw [zpow_sub,zpow_one,← T.move_mul,i,T.move_inv _ h]

structure Cover (T : Motion G A) where
  gen : ℕ → G
  nested : ∀ i, Power (gen (i+1)) (gen i)
  cover : ∀ x : G, ∀ᶠ i in atTop, Power (gen i) x
  fix : ∀ i a, T.tr (gen i) a = a → ∀ g, T.tr g a = a
  solve : ∀ i, ∀ n, ∀ f : C G A (n+2), T.move (gen i) f = f → δ f = 0 →
    ∃ b, T.move (gen i) b = b ∧ δ b = f

namespace Cover
variable (U : Cover T)

lemma extend (i : ℕ) (a : C G A n) (ha : T.move (U.gen i) a = a) :
    ∃ w, T.Equivariant w ∧ ∀ v, (∀ j, Power (U.gen i) (v j)) → w v = a v := by
  cases n with
  | zero =>
    refine ⟨a,?_,fun _ _ => rfl⟩
    intro g;ext v
    have he := congrFun ha v
    rw [move_apply,show L (U.gen i) ∘ v = v from Subsingleton.elim _ _] at he
    rw [move_apply,show L g ∘ v = v from Subsingleton.elim _ _]
    exact U.fix i _ he g
  | succ n =>
    refine ⟨_,T.equiv_normalize a,fun v hv => ?_⟩
    exact congrFun (T.move_inv _ (move_power ha (hv 0))) v

lemma improve (i : ℕ) (b : C G A (n+1)) (hb : T.move (U.gen i) b = b)
    (h : T.move (U.gen (i+1)) (δ b) = δ b) :
    ∃ c : C G A (n+1), T.move (U.gen (i+1)) c = c ∧ δ c = δ b ∧
      ∀ v, (∀ j, Power (U.gen i) (v j)) → c v = b v := by
  obtain ⟨c,hc,dc⟩ := U.solve (i+1) _ _ h (square b)
  have hd : T.move (U.gen i) (c-b) = c-b := by rw [map_sub,hb,move_power hc (U.nested i)]
  have hs : δ (c-b) = 0 := by rw [map_sub,dc,sub_self]
  have ha : ∃ w : C G A n, T.move (U.gen i) w = w ∧ δ w = c-b := by
    cases n with
    | zero =>
      let w : C G A 0 := fun _ => (c-b) (fun _ => 1)
      have hw : δ w = c-b := by
        ext v;rw [δ_empty _ _ (nilVec G)]; exact closed_one 1 _ hs _ _
      have ht := congrFun hd (fun _ => 1)
      rw [move_apply,closed_one 1 _ hs _ (fun _ => 1)] at ht
      exact ⟨w,funext fun _ => ht,hw⟩
    | succ n => exact U.solve i _ _ hd hs
  obtain ⟨a,ha,da⟩ := ha
  obtain ⟨w,hw,ew⟩ := U.extend i a ha
  refine ⟨c-δ w,by rw [map_sub,hc,hw.closed],by rw [map_sub,dc,square,sub_zero],?_⟩
  intro v hv
  have he : δ w v = δ a v := by
    rw [δ_apply,δ_apply]
    exact Finset.sum_congr rfl fun j _ =>
      congrArg ((-1:ℤ)^j.val • ·) (ew _ (fun k => hv _))
  rw [Pi.sub_apply,he,da,Pi.sub_apply,sub_sub_cancel]

theorem coherent (f : C G A (n+2)) (hf : T.Equivariant f) (hc : δ f = 0) :
    ∃ b : ℕ → C G A (n+1), (∀ i, T.move (U.gen i) (b i) = b i) ∧
      (∀ i, δ (b i) = f) ∧
      ∀ i v, (∀ j, Power (U.gen i) (v j)) → b (i+1) v = b i v := by
  let S (i : ℕ) := {b : C G A (n+1) // T.move (U.gen i) b = b ∧ δ b = f}
  have step (i : ℕ) (b : S i) :
      ∃ c : S (i+1), ∀ v, (∀ j, Power (U.gen i) (v j)) → c.val v = b.val v := by
    obtain ⟨c,he,hd,ha⟩ := U.improve i _ b.property.1 (by rw [b.property.2,hf])
    exact ⟨⟨c,he,hd.trans b.property.2⟩,ha⟩
  obtain ⟨b,hb,db⟩ := U.solve 0 _ f (hf _) hc
  let B : ∀ i, S i := Nat.rec ⟨b,hb,db⟩ (fun i a => (step i a).choose)
  exact ⟨fun i => (B i).val,fun i => (B i).property.1,fun i => (B i).property.2,
    fun i => (step i (B i)).choose_spec⟩

include U in
theorem acyclic (n : ℕ) : T.Acyclic (n+1) := by
  intro f hf hc
  obtain ⟨b,hb,db,eb⟩ := U.coherent f hf hc
  have hs (v : Vec G (n+1)) : ∃ a, ∀ᶠ i in atTop, b i v = a := by
    obtain ⟨k,hk⟩ := eventually_atTop.mp
      (eventually_all.mpr (fun j => U.cover (v j)))
    refine ⟨b k v,eventually_atTop.mpr ⟨k,?_⟩⟩
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => rfl
    | succ j hj ih => exact (eb j v (hk j hj)).trans ih
  choose B hB using hs
  refine ⟨B,?_,?_⟩
  · intro g;ext v
    obtain ⟨i,hi,h₁,h₂⟩ := ((U.cover g).and ((hB v).and (hB (L g ∘ v)))).exists
    rw [move_apply,← h₁,← h₂]
    exact congrFun (move_power (hb i) hi) v
  · ext v
    obtain ⟨i,hi⟩ := (eventually_all.mpr (fun j : Fin (n+2) => hB (v ∘ j.succAbove))).exists
    rw [← db i,δ_apply,δ_apply]
    exact Finset.sum_congr rfl fun j _ => congrArg ((-1:ℤ)^j.val • ·) (hi j).symm

end Cover
end HaefligerThurston.RationalCE.Motion
