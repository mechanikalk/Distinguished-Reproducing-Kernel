import ReturnGridBasis
set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 18000000
set_option maxRecDepth 20000

namespace Concise.FiniteGrid
open ClaudeModel ClaudeModel.Fld
variable {F : Type} [Fld F]

variable {X Y O x y z l P R S T : Pt F}

def coord (u z p : Pt F) : F := value p u * Fld.inv (value p z)

theorem axis_point (p x z : Pt F) (q : Q p x) : coord x z p = 𝟘 := by
  unfold coord
  rw [(incident _ _).mp q,zero_mul]

theorem live (ny : ¬ Q P y) (nz : ¬ Q P z) : coord y z P ≠ 𝟘 := by
  have d := mulI (nonzero _ _ nz)
  apply mul_ne (nonzero _ _ ny)
  intro h
  rw [h,mul_zero] at d
  exact Fld.one_ne_zero d.symm

theorem slope (hx : ¬ Q X x ∧ Q X y ∧ Q X z)
    (hy : Q Y x ∧ ¬ Q Y y ∧ Q Y z) (v : ¬ Q Y l) :
    ∃ a b : F, ∀ p, Q p l → value p y = a * value p x + b * value p z := by
  obtain ⟨c,d,e,f⟩ := equation hx hy l
  have nd : d ≠ 𝟘 := by
    intro h
    have w := f Y
    rw [h,(incident _ _).mp hy.1,(incident _ _).mp hy.2.2] at w
    exact nonzero _ _ v (w.trans (by fring))
  obtain ⟨j,hj⟩ : ∃ j, d * j = 𝟙 := ⟨_,mulI nd⟩
  refine ⟨-(c*j),-(e*j),fun p q => ?_⟩
  have h := f p
  rw [(incident _ _).mp q] at h
  calc
    _ = (d*j)*value p y + -(j*𝟘) := by rw [hj]; fring
    _ = _ := by rw [h]; fring

theorem finite {a b : F} (q : value P y = a * value P x + b * value P z)
    (n : ¬ Q P z) : coord y z P = a * coord x z P + b := by
  unfold coord
  rw [q,add_mul,mulA a,mulA b,mulI (nonzero _ _ n),mul1 b]

theorem vanishes {a b : F} (q : value O y = a * value O x + b * value O z)
    (ho : Q O x ∧ Q O y ∧ ¬ Q O z) : b = 𝟘 := by
  have h := finite q ho.2.2
  rw [axis_point _ _ _ ho.2.1,axis_point _ _ _ ho.1,mul_zero,zero_add] at h
  exact h.symm

theorem equal_coord (hx : ¬ Q X x ∧ Q X y ∧ Q X z)
    (hy : Q Y x ∧ ¬ Q Y y ∧ Q Y z)
    (par : parallel Q X Y P R S)
    (p : ¬ Q P z) (r : ¬ Q R z) (s : ¬ Q S z) :
    coord y z P = coord y z R ∧ coord y z P = coord y z S := by
  obtain ⟨line,hor,v,pa,ra,sa⟩ := par
  obtain ⟨a,b,f⟩ := slope hx hy v
  have t := f X hor
  rw [(incident _ _).mp hx.2.1,(incident _ _).mp hx.2.2,mul_zero,add0,mulC] at t
  have az := mul_cancel (nonzero _ _ hx.1) (t.symm.trans (mul_zero _).symm)
  subst a
  have all (A) (ha : Q A line) (na : ¬ Q A z) : coord y z A = b := by
    rw [finite (f A ha) na,zero_mul,zero_add]
  exact ⟨(all P pa p).trans (all R ra r).symm,(all P pa p).trans (all S sa s).symm⟩

theorem through_origin (hx : ¬ Q X x ∧ Q X y ∧ Q X z)
    (hy : Q Y x ∧ ¬ Q Y y ∧ Q Y z) (ho : Q O x ∧ Q O y ∧ ¬ Q O z)
    (v : ¬ Q Y l) (o : Q O l) :
    ∃ a : F, ∀ p, Q p l → value p y = a * value p x ∧
      (¬ Q p z → coord y z p = a * coord x z p) := by
  obtain ⟨a,b,f⟩ := slope hx hy v
  have bz := vanishes (f O o) ho
  subst b
  refine ⟨a,fun p q => ⟨?_,fun n => ?_⟩⟩
  · rw [f p q,zero_mul,add0]
  · rw [finite (f p q) n,add0]

#print axioms coord
#print axioms axis_point
#print axioms live
#print axioms slope
#print axioms finite
#print axioms vanishes
#print axioms equal_coord
#print axioms through_origin
end Concise.FiniteGrid
