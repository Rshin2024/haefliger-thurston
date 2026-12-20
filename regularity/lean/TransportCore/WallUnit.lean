import TransportCore.WallRetract

/-! Basic linearity and projection identities for the face splitting. -/
noncomputable section
namespace FiniteOrderTools.Refinement.Tuples
variable {X Y Z W : Type} {n m k : ℕ}


variable {A : Type} [AddCommGroup A] (f g : Bil X Y A)

lemma eps_cone (x : X) (z : Normal X) : eps X (cone x z) = 0 := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih ik => simp [ih,ik]
  | init p ps => simp

lemma unit_value (x : X) (m : ℤ) : (augmentation x).unit m = m • simplex [x] :=
  map_zsmul (q X) m (word [x])

lemma eps_map (φ : X → Y) (z : Normal X) : eps Y (induced φ z) = eps X z := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih ik => simp [ih,ik]
  | init p ps => cases ps <;> simp

lemma d_cone (x : X) (z : Normal X) :
    d X (cone x z) = z - (augmentation x).unit (eps _ z) - cone x (d _ z) :=
  eq_sub_of_add_eq (contraction x z)

lemma cut_minus (l : List (X × Y)) : cut (f-g) l = cut f l - cut g l := by
  induction l generalizing f g with
  | nil => simp [cut]
  | cons p ps ih =>
    have e : liftX (f-g) p.1 = liftX f p.1 - liftX g p.1 := by ext; simp
    rw [cut,cut,cut,e,ih,AddMonoidHom.sub_apply,AddMonoidHom.sub_apply]
    abel

lemma aw_minus (z : Normal (X × Y)) : aw (f-g) z = aw f z - aw g z := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih];abel
  | add _ _ ih ik => simp only [map_add,ih,ik];abel
  | init p ps => rw [aw_simplex,aw_simplex,aw_simplex,cut_minus]

def atUnit (x : X) := f.comp ((augmentation x).unit.comp (eps X))
lemma atUnit_apply (x : X) (z : Normal X) :
    atUnit f x z = f ((augmentation x).unit (eps _ z)) := rfl

lemma aw_unit (x : X) (z : Normal (X × Y)) :
    aw (atUnit f x) z = f (simplex [x]) (induced Prod.snd z) := by
  have t (y : X) : liftX (atUnit f x) y = 0 := by
    apply AddMonoidHom.ext
    intro a
    rw [liftX_apply,atUnit_apply,eps_cone,map_zero,map_zero,AddMonoidHom.zero_apply]
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp only [map_neg,ih]
  | add _ _ ih ik => simp only [map_add,ih,ik]
  | init p ps =>
    rw [aw_simplex,cut,t,cut_zero,add_zero,atUnit_apply,eps_point,unit_value,one_zsmul,
      induced_simplex]

lemma aw_zero (z : Normal (X × Y)) : aw (0 : Bil X Y A) z = 0 := by
  induction z using normal_induction with
  | zero => simp
  | neg _ ih => simp [ih]
  | add _ _ ih ik => simp [ih,ik]
  | init p ps => rw [aw_simplex,cut_zero]

end FiniteOrderTools.Refinement.Tuples
