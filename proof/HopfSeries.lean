import HopfEigen

/-!
# Dilation on the lower central factors

An automorphism which is a power on each generator modulo the center
acts by powers on generators of each positive lower central factor.
The exponent on a commutator is the product of the exponents.
-/

namespace HaefligerThurston.Hopf.Dilation
open Subgroup
open scoped commutatorElement

variable {G : Type} [Group G] {n k : ℕ} {x y : G}

lemma left_power (hc : ⁅x,y⁆ ∈ center G) (a : ℕ) : ⁅x^a,y⁆ = ⁅x,y⁆^a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [pow_succ, commutatorElement_mul_left_eq_conj_mul, ih, mem_center_iff.mp hc,
      mul_inv_cancel_right, pow_succ']

lemma right_power (hc : ⁅x,y⁆ ∈ center G) (a : ℕ) : ⁅x,y^a⁆ = ⁅x,y⁆^a := by
  have h : ⁅y,x⁆ ∈ center G := by
    rw [← commutatorElement_inv]
    exact inv_mem hc
  rw [← commutatorElement_inv, left_power h, ← inv_pow, commutatorElement_inv]

lemma both_powers (hc : ⁅x,y⁆ ∈ center G) (a b : ℕ) :
    ⁅x^a,y^b⁆ = ⁅x,y⁆^(a*b) := by
  have h : ⁅x^a,y⁆ ∈ center G := by rw [left_power hc]; exact pow_mem hc a
  rw [right_power h, left_power hc, pow_mul]

lemma remove_left {u v : G} (h : u / v ∈ center G) (w : G) :
    ⁅u,w⁆ = ⁅v,w⁆ := by
  have c (z : G) : z * (u/v) = (u/v) * z := mem_center_iff.mp h z
  calc
    ⁅u,w⁆ = ⁅u/v * v,w⁆ := by rw [div_mul_cancel]
    _ = ⁅v,w⁆ := by
      rw [commutatorElement_mul_left_eq_conj_mul,
        commutatorElement_eq_one_iff_mul_comm.mpr (c w).symm, mul_one, ← c, mul_inv_cancel_right]

lemma remove_right {u v : G} (h : u / v ∈ center G) (w : G) :
    ⁅w,u⁆ = ⁅w,v⁆ := by
  rw [← commutatorElement_inv, remove_left h, commutatorElement_inv]

lemma commute_generators {S T : Set G} (N : Subgroup G) [N.Normal]
    (h : ∀ x ∈ S, ∀ y ∈ T, ⁅x,y⁆ ∈ N) : ⁅closure S, closure T⁆ ≤ N := by
  let q := QuotientGroup.mk' N
  have hc : closure S ≤ (centralizer (q '' T)).comap q := by
    rw [Subgroup.closure_le]
    intro x hx
    change q x ∈ centralizer (q '' T)
    rw [mem_centralizer_iff_commutator_eq_one']
    rintro _ ⟨y,hy,rfl⟩
    rw [← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (h x hx y hy)
  rw [commutator_le]
  intro x hx y hy
  have hx' : q x ∈ centralizer (q '' T) := hc hx
  rw [← centralizer_closure, ← MonoidHom.map_closure, mem_centralizer_iff_commutator_eq_one']
    at hx'
  have e := hx' _ (mem_map_of_mem q hy)
  rw [← map_commutatorElement] at e
  exact (QuotientGroup.eq_one_iff _).mp e

abbrev level (G : Type) [Group G] (k : ℕ) := (⊤ : Subgroup G).lowerCentralSeries k
abbrev Q (G : Type) [Group G] (k : ℕ) := QuotientGroup.mk' (level G k)

lemma central_level (h : x ∈ level G k) :
    Q G (k+1) x ∈ center (G ⧸ level G (k+1)) := by
  rw [mem_center_iff]
  intro u
  refine QuotientGroup.induction_on u ?_
  intro y
  symm
  change Q G (k+1) x * Q G (k+1) y = Q G (k+1) y * Q G (k+1) x
  rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr
    (Subgroup.commutator_mem_commutator h (Subgroup.mem_top y))

lemma central_image {a : G} (ha : a ∈ center G) (k : ℕ) :
    Q G k a ∈ center (G ⧸ level G k) := by
  rw [mem_center_iff]
  intro u
  refine QuotientGroup.induction_on u ?_
  intro y
  exact congrArg (Q G k) (mem_center_iff.mp ha y)

variable (D : G ≃* G)

def seed (n : ℕ) : Set G := {x | ∃ m : ℕ, n ∣ m ∧ D x / x^m ∈ center G}

def strong (n k : ℕ) : Set G := {x | x ∈ level G k ∧
  ∃ m : ℕ, n ∣ m ∧ D x / x^m ∈ level G (k+1)}

def weak (n k : ℕ) : Set G := {x | x ∈ level G k ∧ ∃ m : ℕ, n ∣ m ∧
    Q G (k+2) (D x / x^m) ∈ center (G ⧸ level G (k+2))}

lemma seed_weak : seed D n ⊆ weak D n 0 := by
  rintro x ⟨m,hm,e⟩
  exact ⟨mem_top x,m,hm,central_image e 2⟩

lemma strong_weak : strong D n k ⊆ weak D n k := by
  rintro x ⟨hx,m,hm,e⟩
  exact ⟨hx,m,hm,central_level e⟩

lemma comm_strong (hx : x ∈ weak D n k) (hy : y ∈ seed D n) :
    ⁅x,y⁆ ∈ strong D n (k+1) := by
  let q := Q G (k+2)
  obtain ⟨hx,a,ha,ex⟩ := hx
  obtain ⟨b,hb,ey⟩ := hy
  have hc : ⁅x,y⁆ ∈ level G (k+1) :=
    Subgroup.commutator_mem_commutator hx (Subgroup.mem_top y)
  have hq : ⁅q x,q y⁆ ∈ center (G ⧸ level G (k+2)) := by
    rw [← map_commutatorElement]
    exact central_level hc
  refine ⟨hc,a*b,dvd_mul_of_dvd_left ha b,?_⟩
  have ex' : q (D x) / (q x)^a ∈ center (G ⧸ level G (k+2)) := by
    rw [← map_pow, ← map_div]
    exact ex
  have ey' : q (D y) / (q y)^b ∈ center (G ⧸ level G (k+2)) := by
    rw [← map_pow, ← map_div]
    exact central_image ey _
  apply (QuotientGroup.eq_iff_div_mem (N := level G (k+2))).mp
  change q (D ⁅x,y⁆) = q (⁅x,y⁆^(a*b))
  rw [map_commutatorElement, map_commutatorElement, remove_left ex', remove_right ey',
    both_powers hq, map_pow, map_commutatorElement]

lemma strong_in (n k : ℕ) : closure (strong D n k) ≤ level G k :=
  (Subgroup.closure_le _).mpr (fun _ h => h.1)

lemma next_in_strong (n k : ℕ) : level G (k+1) ≤ closure (strong D n k) := by
  intro x hx
  have hD : D x ∈ level G (k+1) := by
    rw [← Subgroup.characteristic_iff_map_eq.mp
      (inferInstance : (level G (k+1)).Characteristic) D]
    exact mem_map_of_mem _ hx
  exact subset_closure ⟨Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ k) hx,
    0, dvd_zero _, by rw [pow_zero, div_one]; exact hD⟩

lemma normal_strong (n k : ℕ) : (closure (strong D n k)).Normal :=
  Subgroup.commutator_top_right_le_iff.mp
    ((Subgroup.commutator_mono (strong_in D n k) le_rfl).trans (next_in_strong D n k))

theorem generate (hg : closure (seed D n) = ⊤) (k : ℕ) :
    level G (k+1) ≤ closure (strong D n (k+1)) := by
  have h : ∀ j, level G j ≤ closure (weak D n j) →
      level G (j+1) ≤ closure (strong D n (j+1)) := by
    intro j hj
    have := normal_strong D n (j+1)
    exact (Subgroup.commutator_mono hj (ge_of_eq hg)).trans
      (commute_generators _ (fun _ ha _ hb => subset_closure (comm_strong D ha hb)))
  induction k with
  | zero => exact h 0 ((ge_of_eq hg).trans (closure_mono (seed_weak D)))
  | succ k ih => exact h (k+1) (ih.trans (closure_mono (strong_weak D)))

def onQuotient (k : ℕ) : (G ⧸ level G k) ≃* (G ⧸ level G k) :=
  QuotientGroup.congr _ _ D (Subgroup.characteristic_iff_map_eq.mp inferInstance D)

lemma strong_central (hx : x ∈ strong D n k) :
    Q G (k+1) x ∈ centralPowers (onQuotient D (k+1)) n := by
  obtain ⟨hx,m,hm,e⟩ := hx
  refine ⟨central_level hx,m,hm,?_⟩
  change Q G (k+1) (D x) = (Q G (k+1) x)^m
  rw [← map_pow]
  exact QuotientGroup.eq_iff_div_mem.mpr e

theorem torsion_step (hg : closure (seed D n) = ⊤) (hx : x ∈ level G (k+1))
    (ht : x^n = 1) : x ∈ level G (k+2) := by
  have hm := mem_map_of_mem (Q G (k+2)) (generate D hg k hx)
  rw [MonoidHom.map_closure] at hm
  apply (QuotientGroup.eq_one_iff x).mp
  apply torsion_central (onQuotient D (k+2)) (n := n)
  · refine Subgroup.closure_mono ?_ hm
    rintro _ ⟨y,hy,rfl⟩
    exact strong_central D hy
  · change (Q G (k+2) x)^n = 1
    rw [← map_pow, ht, map_one]

/-- The derived subgroup of a nilpotent group with these lifted
dilations has no n-torsion. -/
theorem torsion_derived [Group.IsNilpotent G] (hg : closure (seed D n) = ⊤)
    (hx : x ∈ _root_.commutator G) (ht : x^n = 1) : x = 1 := by
  have h : ∀ k, x ∈ level G (k+1) := by
    intro k
    induction k with
    | zero => exact hx
    | succ k ih => exact torsion_step D hg ih ht
  obtain ⟨k,hk⟩ := Subgroup.nilpotent_iff_lowerCentralSeries.mp
    (inferInstance : Group.IsNilpotent G)
  have H := Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.le_succ k) (h k)
  rwa [hk, Subgroup.mem_bot] at H

end HaefligerThurston.Hopf.Dilation
