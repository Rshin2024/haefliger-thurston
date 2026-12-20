import RankConclusion

/-!
# Saturation by one commuting multiplication

For an endomorphism t, Sat t B is the subspace of v such that t^a v
belongs to B for some a. We use the actual chains, without forming
fractions or assuming a localization comparison on homology.
-/

noncomputable section
namespace HaefligerThurston.Rank
open Module
variable {k M : Type} [Field k] [AddCommGroup M] [Module k M]
  {B Z : Submodule k M} {X D t : End k M}

lemma iter_large {x : M} (s : Stable t B) {a b : ℕ} (e : a ≤ b) (h : t^[a] x ∈ B) :
    t^[b] x ∈ B := by
  rw [show b = b-a+a by omega, Function.iterate_add_apply]
  exact iter_in s h _

def sat (t : End k M) (B : Submodule k M) (h : Stable t B) : Submodule k M where
  carrier := {x | ∃ a : ℕ, t^[a] x ∈ B}
  zero_mem' := ⟨0,B.zero_mem⟩
  add_mem' := by
    rintro x y ⟨a,hx⟩ ⟨b,hy⟩
    refine ⟨max a b,?_⟩
    rw [← Module.End.coe_pow,map_add, Module.End.coe_pow]
    exact B.add_mem (iter_large h (le_max_left a b) hx) (iter_large h (le_max_right a b) hy)
  smul_mem' := by
    rintro c x ⟨a,ha⟩
    refine ⟨a,?_⟩
    rw [← Module.End.coe_pow,map_smul,Module.End.coe_pow]
    exact B.smul_mem c ha

lemma le_sat (h : Stable t B) : B ≤ sat t B h := fun _ hx => ⟨0,hx⟩

lemma sat_cancel (h : Stable t B) {x : M} (hx : t x ∈ sat t B h) : x ∈ sat t B h := by
  obtain ⟨a,ha⟩ := hx
  exact ⟨a+1,by rwa [Function.iterate_succ_apply]⟩

lemma sat_dvd (h : Stable t B) {x : M} {a : ℕ} (hx : t^[a] x ∈ sat t B h) :
    x ∈ sat t B h := by
  obtain ⟨b,hb⟩ := hx
  exact ⟨b+a,by rwa [Function.iterate_add_apply]⟩

lemma sat_stable (h : Stable t B) (s : Stable D B) (e : Function.Commute D t) :
    Stable D (sat t B h) := by
  rintro x ⟨a,ha⟩
  exact ⟨a,by rw [← e.iterate_right a x];exact s ha⟩

lemma sat_unique (h : Stable t B) {x : M} {a : ℕ} (hx : t^[a] x ∈ B) :
    x ∈ sat t B h := ⟨a,hx⟩

lemma scale_iter (weyl : ∀ v, D (X v) = X (D v) + t v) (com : Function.Commute D t)
    (v : M) (n : ℕ) : D^[n+1] (X v) = X (D^[n+1] v) + (n+1) • t (D^[n] v) := by
  induction n with
  | zero => simpa using weyl v
  | succ n ih =>
    rw [Function.iterate_succ_apply' D (n+1) (X v),ih,map_add,weyl,
        Function.iterate_succ_apply' D (n+1) v,map_nsmul, com _,
        ← Function.iterate_succ_apply' D n v, succ_nsmul _ (n+1)]
    abel

end HaefligerThurston.Rank
