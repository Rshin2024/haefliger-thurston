import InterpGrid
import InterpEval

/-!
# Column words and surviving assignments

Columns are put in some fixed order. Within each column the letters occur
in word order. The algebra of operators need not be commutative.
-/

noncomputable section
namespace HaefligerThurston.Interpolation
open MvPolynomial
variable {k A J Γ : Type} {L : ℕ}

def columns (L : ℕ) (l : List J) := l.flatMap (fun j => (List.finRange L).map fun i => (i,j))

theorem columns_nodup (L : ℕ) (l : List J) (hl : l.Nodup) : (columns L l).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro j _
    exact (List.nodup_finRange L).map fun _ _ eq => congrArg Prod.fst eq
  · apply List.Pairwise.imp _ (List.nodup_iff_pairwise_ne.mp hl)
    intro i j hij
    apply List.disjoint_left.mpr
    intro p hp hq
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨b,_,eq⟩ := List.mem_map.mp hq
    exact hij (congrArg Prod.snd eq.symm)

lemma columns_cover (L : ℕ) (l : List J) (all : ∀ j, j ∈ l) :
    ∀ p, p ∈ columns L l := by
  rintro ⟨i,j⟩
  exact List.mem_flatMap.mpr ⟨j,all j,List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩⟩

lemma columns_product [Monoid A] (l : List J) (f : Fin L × J → A) :
    ((columns L l).map f).prod = (l.map fun j => ((List.finRange L).map fun i => f (i,j)).prod).prod := by
  induction l with
  | nil => simp [columns]
  | cons j l ih =>
    change ((((List.finRange L).map fun i => (i,j)) ++ columns L l).map f).prod = _
    rw [List.map_append,List.prod_append,ih,List.map_map,List.map_cons,List.prod_cons]
    rfl

variable [Field k] [Fintype J] [DecidableEq J]

def marker (r : Fin L) (q : MvPolynomial J k) : MvPolynomial (Fin L × J) k :=
  cross (fun p : Fin L × J => X p) * rename (fun j => (r,j)) q

lemma marker_eval (r : Fin L) (q : MvPolynomial J k) (a : Fin L × J → Option J) :
    gate (point k ∘ a) * aeval (point k ∘ a) (marker r q) =
      (gate (point k ∘ a) * cross (point k ∘ a)) *
      aeval (fun j => point k (a (r,j))) q := by
  simp only [marker,cross,map_mul,map_prod,apply_ite,map_one,map_sub,aeval_X,
    aeval_rename,Function.comp_apply,mul_assoc]
  rfl

theorem selection [AddCommMonoid A] [Module (MvPolynomial J k) A]
    (hL : 0 < L) (q : MvPolynomial J k) (hs : ∀ σ : Equiv.Perm J, rename σ q = q)
    (f : (Fin L × J → Option J) → A) :
    (∑ a : Fin L × J → Option J, (gate (point k ∘ a) *
      aeval (point k ∘ a) (marker ⟨0,hL⟩ q)) • f a) =
    (delta k J L * q) • ∑ σ : Equiv.Perm J, f (assigned σ) := by
  symm
  rw [Finset.smul_sum]
  apply Fintype.sum_of_injective assigned (assigned_injective hL)
  · intro a na
    have ha : ∀ σ, a ≠ assigned σ := fun σ he => na ⟨σ,he.symm⟩
    rw [marker_eval,assignment_zero k hL _ ha,zero_mul,zero_smul]
  · intro σ
    rw [marker_eval,assignment_delta]
    have he : aeval (fun j => point k (assigned σ ((⟨0,hL⟩ : Fin L),j))) q = q := by
      simpa only [rename_eq_aeval, Function.comp_def,assigned,point] using hs σ
    rw [he]

variable [Ring A] [Algebra k A] [Algebra (MvPolynomial J k) A]
    [IsScalarTower k (MvPolynomial J k) A] [CharZero k] [Nonempty J]
    {S : Subalgebra k (A × k)} {g : Γ → Option J → A} {χ : Γ → k}

def slotWord (g : Γ → Option J → A) (w : Fin L → Γ) (j : J) :=
  ((List.finRange L).map fun i => g (w i) (some j)).prod

theorem ContainsCurrents.permutation_sum (h : ContainsCurrents S g χ)
    (hL : 0 < L) (q : MvPolynomial J k) (hs : ∀ σ : Equiv.Perm J, rename σ q = q)
    (l : List J) (hl : l.Nodup) (all : ∀ j, j ∈ l) (w : J → Fin L → Γ) :
    ((delta k J L * q) • (∑ σ : Equiv.Perm J,
         (l.map fun j => slotWord g (w j) (σ j)).prod), (0 : k)) ∈ S := by
  have : Nonempty (Fin L) := ⟨⟨0,hL⟩⟩
  have z := h.expand (fun p : Fin L × J => w p.2 p.1) (columns L l)
    (columns_nodup _ _ hl) (columns_cover _ _ all) (marker ⟨0,hL⟩ q)
  rw [selection hL q hs] at z
  simp_rw [columns_product] at z
  exact z

end HaefligerThurston.Interpolation
