import HigherRealBarShift

/-!
# Modulo-m acyclicity for uniquely m-divisible abelian groups

Induction on the degree shows that the multiplication coproduct of each
normalized cocycle is primitive modulo coboundaries. Iterating gives the
action of the mth power map as multiplication by m on that class.
-/

noncomputable section
namespace HaefligerThurston.Homogeneous

variable {G D A : Type} [Group G] [CommGroup D] [AddCommGroup A] {m n : ℕ}

def product (G : Type) [Group G] : Extension G (G × G) G where
  j := MonoidHom.inl G G
  p := MonoidHom.snd G G
  s := fun x => (1,x)
  inj := fun _ _ h => congrArg Prod.fst h
  ps := fun _ => rfl
  ker := fun ⟨x,y⟩ => by simp [eq_comm]

def axis (G : Type) [Group G] : Set (G × G) := {g | g.1 = 1}

lemma product_side (G : Type) [Group G] : (product G).Side (axis G) where
  includes := fun _ q => rfl
  retract := fun ⟨x,y⟩ hx => Prod.ext (show (1:G) = x from Eq.symm hx) rfl
  stable := fun q ⟨x,y⟩ hx => by
    change (1:G)⁻¹ * x = 1
    rw [inv_one,one_mul];exact hx

def TimesZero (f : C G A n) : C G A n := fun _ => f (fun _ => 1)

lemma zero_inv (f : C G A n) : Inv (TimesZero f) := fun _ => rfl

lemma zero_closed (f : C G A n) (hc : δ f = 0) : δ (TimesZero f) = 0 := by
  change δ (pull (fun _ : G => (1:G)) f) = 0
  rw [δ_pull,hc,map_zero]

lemma zero_exact (f : C G A (n+1)) (hc : δ f = 0) : Exact (TimesZero f) := by
  have he := ins_δ (1:G) (TimesZero f)
  rw [zero_closed f hc,map_zero, eq_comm, sub_eq_zero] at he
  exact ⟨_,fun _ => rfl,he.symm⟩

def defect (f : C D A n) : C (D × D) A n :=
  pull mulMonoidHom f - pull (MonoidHom.fst D D) f - pull (MonoidHom.snd D D) f

theorem defect_exact (hlow : ∀ k, 0 < k → k < n → Acyclic D A k)
    (f : C D A (n+1)) (h : Inv f) (hc : δ f = 0) (hz : f (fun _ => 1) = 0) :
    Exact (defect f) := by
  apply Extension.relative (product_side D) _ _ _ _ _ hlow (Or.inl ⟨1,rfl⟩)
  · exact ((h.pull _).sub (h.pull _)).sub (h.pull _)
  · simp only [defect,map_sub,δ_pull,hc,map_zero,sub_zero]
  · intro v hv
    change f (fun i => (v i).1 * (v i).2) - f (fun i => (v i).1) - f (fun i => (v i).2) = 0
    have he : ∀ i, (v i).1 = 1 := hv
    simp only [he,one_mul,hz,sub_zero,sub_self]
  · have he : pull (product D).j (defect f) = 0 := by
      ext v
      change f (fun i => v i * 1) - f v - f (fun _ => 1) = 0
      simp only [mul_one,hz,sub_self]
    rw [he]; exact Exact.zero

theorem powers (f : C D A (n+1)) (hz : f (fun _ => 1) = 0)
    (he : Exact (defect f)) (k : ℕ) :
    Exact (pull (fun g : D => g^k) f - k • f) := by
  induction k with
  | zero =>
    have hc : pull (fun g : D => g^0) f = 0 := by
      ext v; simp only [pull_apply,Function.comp_def,pow_zero,hz, Pi.zero_apply]
    rw [hc,zero_smul,sub_zero];exact Exact.zero
  | succ k ih =>
    let j : D →* D × D := (powMonoidHom k).prod (MonoidHom.id D)
    have hd : pull j (defect f) =
        pull (fun g : D => g^(k+1)) f - pull (fun g : D => g^k) f - f := by
      ext v
      change f (fun i => v i ^ k * v i) - f (fun i => v i ^ k) - f v = _
      simp only [Pi.sub_apply,pull_apply,Function.comp_def,pow_succ]
    have hx := (he.pull j).add ih
    rw [hd] at hx
    rw [succ_nsmul, show pull (fun g : D => g^(k+1)) f - (k • f + f) =
      pull (fun g : D => g^(k+1)) f - pull (fun g : D => g^k) f - f +
        (pull (fun g : D => g^k) f - k • f) by abel]
    exact hx

def UniquePower (G : Type) [Group G] (m : ℕ) : Prop :=
  Function.Bijective (fun g : G => g^m)

def Exponent (A : Type) [AddCommGroup A] (m : ℕ) : Prop := ∀ a : A, m • a = 0

theorem abelian (hD : UniquePower D m) (hA : Exponent A m) (hn : 0 < n) :
    Acyclic D A n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro f hf hc
    let g := f - TimesZero f
    have hg : Inv g := hf.sub (zero_inv _)
    have hcg : δ g = 0 := by rw [show g = _ from rfl, map_sub,hc,zero_closed f hc,sub_zero]
    have hzg : g (fun _ => 1) = 0 := sub_self _
    have hd := defect_exact (fun k hk hk' => ih k hk' hk) g hg hcg hzg
    have he := powers g hzg hd m
    have hz : m • g = 0 := funext fun v => hA (g v)
    rw [hz,sub_zero] at he
    let e : D ≃* D := MulEquiv.ofBijective (powMonoidHom m) hD
    have ht := he.pull e.symm.toMonoidHom
    rw [pull_pull,show (fun x : D => x^m) ∘ e.symm.toMonoidHom = id from
      funext fun x => e.apply_symm_apply x, pull_id] at ht
    have hx := ht.add (zero_exact f hc)
    unfold g at hx
    rwa [sub_add_cancel] at hx

end HaefligerThurston.Homogeneous
