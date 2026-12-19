import SlotPacking
import DiskHomology

/-! Assemble an ordinary H₂ theorem directly from pointwise box data
and finitely many types of raw transitions. -/
noncomputable section
open Filter
namespace HaefligerThurston.Slots
open HaefligerThurston.Summation HaefligerThurston.Local

variable {G X : Type} [Group G] [MulAction G X] {D : Scale G}

def origin (x : Grid G) (k : ℕ) := pick (fun _ => 0) k (mask (rows (fun i => i.2 = 0)) x)

lemma origin_empty (x : Grid G) (ν k : ℕ) (i : Index) (h : i ≠ (0,0)) :
    read (origin x k) ν i = 1 := by
  obtain ⟨r,j⟩ := i
  by_cases hj : j=0
  · subst j
    have hr : r ≠ 0 := fun e => h (by rw [e])
    simp [read,origin,pick,mask,rows,hr]
  · simp [read,origin,pick,hj]

lemma origin_read (x : Grid G) (ν k : ℕ) : read (origin x k) ν (0,0) = x (ν,0) k := by
  simp [read,origin,pick,mask,rows]

namespace Box
variable (B : Box D X) [FaithfulSMul G X]

lemma first (x : Grid G) (k : ℕ) (hx : x ∈ B.small) (g : G) (u : D.K)
    (hi : tail (fun ν => x (ν,0) k) = (B.preserved.act g u).val) :
    B.preserved.act (B.J*g) u = B.raw (origin x k) := by
  have hu : origin x k ∈ B.L := B.includeSmall (B.extraction (B.minor hx _) _ _)
  rw [Preserved.act_mul, B.raw_value _ hu]
  apply Subtype.ext
  rw [Preserved.act_value,←hi]
  let a : B.L := ⟨origin x k,hu⟩
  change tail (fun ν => B.J * x (ν,0) k * B.J⁻¹) = tail (B.seq a)
  apply tail_eq.mpr
  apply Eventually.of_forall
  intro ν
  rw [← origin_read x ν k]
  exact (B.chart a ν).first (B.support _ hu) (origin_empty x ν k)

/-- All transition hypotheses involve only points in the raw group.
Rules are equations in free groups and occur in finitely many types. -/
structure Evolution (l : Word D.K) where
  w : Table G
  supportA : w.a ∈ B.small
  supportB : w.b ∈ B.small
  prefixes : w.u ∈ B.small
  g : G
  padA : ∀ ν j, l.length ≤ j → w.a (ν,0) j = 1
  padB : ∀ ν j, l.length ≤ j → w.b (ν,0) j = 1
  closes : ∀ ν, run (w.c (ν,0)) l.length = 1
  a0 : ∀ k < l.length, tail (fun ν => w.a (ν,0) k) = (B.preserved.act g (entry l k).1).val
  b0 : ∀ k < l.length, tail (fun ν => w.b (ν,0) k) = (B.preserved.act g (entry l k).2).val
  count : ℕ
  key : Row → ℕ
  bound : ∀ i, key i < count
  rules : ∀ k < count, B.packing.ByRule w w.next (fun i => key i = k)

variable {B}

def Evolution.trace {l : Word D.K} (p : B.Evolution l) : BaseTrace G D.constants l where
  t := {
    B := B.packing
    w := p.w
    J := B.preserved.act (B.J*p.g)
    good := ⟨p.supportA,p.supportB,p.prefixes⟩
    first := {
      padA := p.padA
      padB := p.padB
      closes := p.closes
      imageA := fun k hk => B.first _ k p.supportA p.g _ (p.a0 k hk)
      imageB := fun k hk => B.first _ k p.supportB p.g _ (p.b0 k hk)
    }
    steps := B.packing.programOfRules _ _ p.bound p.rules
  }
  row := B.preserved.act_constant _
  col := B.preserved.act_constant _
  start := B.preserved.act_constant _

theorem traces (B : Box D X) (evo : ∀ l : Word D.K, val l = 1 → Nonempty (B.Evolution l))
    (l : Word D.K) (hl : val l = 1) : Nonempty (BaseTrace G D.constants l) :=
  (evo l hl).map Evolution.trace

/-- Integrate the slot calculation with the contractible-subgroup route. -/
theorem group_homology (B : Box D X) (cov : D.Covered) (W : D.Splitting)
    (evo : ∀ l : Word D.K, val l = 1 → Nonempty (B.Evolution l))
    (x : groupHomology (Rep.trivial ℤ G ℤ) 2) : x = 0 :=
  Integral.vanish cov W G (B.traces evo) x

/-- The local triangle argument uses no homotopy hypothesis on the
supporting subgroups. -/
theorem triangle_homology {C₃ C₂ C₁ : Type} [AddCommGroup C₃] [AddCommGroup C₂] [AddCommGroup C₁]
    (B : Box D X) (W : D.Splitting) (T : Triangles D C₃ C₂ C₁)
    (evo : ∀ l : Word D.K, val l = 1 → Nonempty (B.Evolution l))
    (p : ∀ a ∈ D.constants, Nonempty (T.Transport a)) :
    T.d.ker = T.fill.range :=
  T.degree_two W G D.constants (B.traces evo) p

end Box
end HaefligerThurston.Slots
