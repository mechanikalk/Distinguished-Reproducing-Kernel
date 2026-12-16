import FrameBlock

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 20000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.EventFrame
open ClaudeModel ClaudeModel.Fld ClaudeModel.RingFast
variable {F X : Type} [Fld F] {G : X → X → F} {q : X → X} {u v x y : X} {a b c t : F}

theorem scalar_collapse (sq : (two*t)*(two*t) = -𝟙)
    (rel : -c = t*(two*t*a + t*(a+c))) : c=a := by
  apply mul_cancel (three_ne (F:=F))
  calc
    _ = three*c + four*((-c) + -(t*(two*t*a + t*(a+c)))) := by rw [rel,addN,mul_zero,add0]
    _ = -(two*t*(two*t))*(three*a) + -((two*t*(two*t) + 𝟙)*c) := by
      fring [two,four,three]
    _ = _ := by rw [sq,neg_neg,one_mul,neg_add,zero_mul,neg_zero,add0]

/-- A nonzero scalar correction makes the entire Gram table an
    outer product, even when the carrier has no given dimension. -/
theorem shifted_line (her : ∀ x y, (G x y)† = G y x) (gen : Generated G q u v)
    (iso : ∀ x y, G (q x) (q y)=G x y) (nz : G u u ≠ 𝟘)
    (shift : G u v + -G v u=t) (nt : t≠𝟘) (x y : X) :
    G u u * G x y = G x u * G u y := by
  have row := shift_row her gen iso nz shift nt
  have sk : t†= -t := by
    subst t
    rw [cjA,cjN,her,her]
    fring
  have col (z : X) : G z (q u)= -(two*t*G z u) := by
    rw [←her (q u) z,row,cjM,cjM,her,sk,show (two : F) = 𝟙 + 𝟙 from rfl,cjA,cj1]
    fring
  have act (z : X) : G u u * G (q z) y = t*(G z u*G u y+G u u*G z y) := by
    rw [block_formula her gen shift,row,col]
    fring [two,three]
  have rel := act (q x)
  rw [event_square her gen iso,mul_neg,pair_transpose her gen x u,col,neg_neg,
      act,mulA (two*t)] at rel
  exact scalar_collapse (shift_value her gen iso nz shift nt) rel

theorem coincident_contacts (nz : G u u ≠ 𝟘)
    (line : ∀ x y, G u u*G x y=G x u*G u y) {w z : X}
    (wx : G w x= -𝟙) (wz : G w z= -𝟙) (y : X) : G y x=G y z := by
  have p := line w x
  have r := line w z
  rw [wx] at p
  rw [wz] at r
  have n : G w u≠𝟘 := fun e => mul_ne nz neg_one_ne_zero (p.trans (by rw [e,zero_mul]))
  exact mul_cancel nz (by rw [line,line,mul_cancel n (p.symm.trans r)])

#print axioms scalar_collapse
#print axioms shifted_line
#print axioms coincident_contacts
end Concise.FieldModel.EventFrame
