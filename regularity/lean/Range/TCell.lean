import Range.TBase

/-! Finite shapes, fixed-dimensional cells and the arrows between shapes. -/
noncomputable section
namespace HTRange

variable {p B k : ℕ}

private abbrev BoundedAddr (p B : ℕ) := Fin 2 × (Fin p → Fin (B+1))

private def shapeCode (s : Shape p B) :
    Σ n : Fin (p+2), Fin (n.val+1) → BoundedAddr p B :=
  ⟨⟨s.dim, Nat.lt_succ_of_le s.le⟩, fun v =>
    (⟨(s.V v).1, Nat.lt_succ_of_le (s.tag v)⟩,
      fun i => ⟨(s.V v).2 i, Nat.lt_succ_of_le (s.offset v i)⟩)⟩

private theorem shapeCode_injective : Function.Injective (@shapeCode p B) := by
  rintro ⟨j, hj, V, hn, ht, ho⟩ ⟨l, hl, W, hn', ht', ho'⟩ h
  have hdim : j = l := congrArg (fun a => a.1.val) h
  subst l
  have he := eq_of_heq (Sigma.mk.inj h).2
  have hV : V = W := by
    funext v
    exact congrArg (fun f : Fin (j+1) → BoundedAddr p B =>
      ((f v).1.val, fun i => ((f v).2 i).val)) he
  subst W
  rfl

instance shapeFintype (p B : ℕ) : Fintype (Shape p B) :=
  Fintype.ofInjective shapeCode shapeCode_injective

namespace Cell

/-- The tuple with its domain written using the specified dimension. -/
def V (s : Cell p B k) : Fin (k+1) → Addr p :=
  fun v => s.val.V (Fin.cast (congrArg Nat.succ s.property.symm) v)

theorem V_injective : Function.Injective (@V p B k) := by
  rintro ⟨⟨j, hj, U, hn, ht, ho⟩, hjk⟩ ⟨⟨l, hl, W, hn', ht', ho'⟩, hlk⟩ h
  change j = k at hjk
  change l = k at hlk
  subst j
  subst l
  change U = W at h
  subst W
  rfl

theorem le (s : Cell p B k) : k ≤ p+1 := s.property ▸ s.val.le

theorem normal (s : Cell p B k) : anchor B s.V = 0 := by
  rcases s with ⟨s, rfl⟩
  exact s.normal

theorem tag (s : Cell p B k) (v : Fin (k+1)) : (s.V v).1 ≤ 1 :=
  s.val.tag _

theorem offset (s : Cell p B k) (v : Fin (k+1)) (i : Fin p) :
    (s.V v).2 i ≤ B := s.val.offset _ _

def mk (V : Fin (k+1) → Addr p) (le : k ≤ p+1) (normal : anchor B V = 0)
    (tag : ∀ v, (V v).1 ≤ 1) (offset : ∀ v i, (V v).2 i ≤ B) : Cell p B k :=
  ⟨⟨k, le, V, normal, tag, offset⟩, rfl⟩

variable (U : Fin (k+1) → Addr p) (h : k ≤ p+1) (hn : anchor B U = 0)
  (ht : ∀ v, (U v).1 ≤ 1) (ho : ∀ v i, (U v).2 i ≤ B)

@[simp] theorem mk_V : (mk U h hn ht ho).V = U := rfl

@[simp] theorem V_mk (v : Fin (k+1)) : (mk U h hn ht ho).V v = U v := rfl

@[simp] theorem mk_val :
    (mk U h hn ht ho).val = (⟨k, h, U, hn, ht, ho⟩ : Shape p B) := rfl

@[simp] theorem mk_V_self (s : Cell p B k) :
    mk s.V s.le s.normal s.tag s.offset = s :=
  V_injective rfl

end Cell

instance cellFintype (p B k : ℕ) : Fintype (Cell p B k) :=
  inferInstanceAs (Fintype {s : Shape p B // s.dim = k})

/- The zero-depth vertex exists even when the base B is zero. There the
   join formula determines the shift without division by a power of B. -/
private theorem arrowCode_injective (s t : Shape p B) :
    Function.Injective (fun f : Arrow s t => fun v => f.pos v) := by
  rintro ⟨u, a, e⟩ ⟨v, b, f⟩ h
  have huv : u = v := DFunLike.coe_injective h
  subst v
  obtain ⟨x, _, hx⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun w => (t.V w).1)
  have hz : (t.V x).1 = 0 := hx.symm.trans (congrArg Prod.fst t.normal)
  have he := (e x).symm.trans (f x)
  have hab : a = b := by
    refine Prod.ext (Nat.add_right_cancel (congrArg Prod.fst he)) ?_
    funext i
    have hi := congrFun (congrArg Prod.snd he) i
    simpa only [join, hz, pow_zero, one_mul, add_left_inj] using hi
  subst b
  rfl

instance arrowFintype (s t : Shape p B) : Fintype (Arrow s t) :=
  Fintype.ofInjective (fun f : Arrow s t => fun v => f.pos v) (arrowCode_injective s t)

end HTRange
