import GrowthTransfer

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.FieldModel.PhaseGrowth
open ClaudeModel ClaudeModel.Fld ClaudeModel.CycleForms
variable {F X : Type} [Fld F]

/-- The base is recovered inside the given field. -/
def RealPart (F : Type) [Fld F] := {a : F // a† = a}

def val (z : RealPart F) : F := z.1

theorem value_fixed (z : RealPart F) : (val z)† = val z := z.property
theorem val_equal {x y : RealPart F} (p : val x = val y) : x=y := by
  exact Subtype.ext p

/-- chartInv handles zero without imposing an extra convention on F. -/
theorem fixed_inverse {a : F} (ha : a†=a) : (chartInv a)† = chartInv a := by
  rcases Fld.dec a 𝟘 with eq|ne
  · rw [eq,chartInv_zero,cj0]
  rw [chartInv_nonzero ne]
  exact self_conj_inv ha (mulI ne)

@[implicit_reducible]
def realField (st : StableReturn (compactPoint (F:=F)) negPoint) :
    Fld (RealPart F) where
  zero := ⟨𝟘,cj0⟩
  one := ⟨𝟙,cj1⟩
  add a b := ⟨val a + val b,by rw [cjA,value_fixed,value_fixed]⟩
  mul a b := ⟨val a * val b,by rw [cjM,value_fixed,value_fixed]⟩
  neg a := ⟨-val a,by rw [cjN,value_fixed]⟩
  inv a := ⟨chartInv (val a),fixed_inverse (value_fixed a)⟩
  conj := id
  add_assoc a b c := val_equal (addA (val a) (val b) (val c))
  add_comm a b := val_equal (addC (val a) (val b))
  add_zero a := val_equal (add0 (val a))
  add_neg a := val_equal (addN (val a))
  mul_assoc a b c := val_equal (mulA (val a) (val b) (val c))
  mul_comm a b := val_equal (mulC (val a) (val b))
  mul_one a := val_equal (mul1 (val a))
  mul_add a b c := val_equal (mulD (val a) (val b) (val c))
  mul_inv a hn := by
    have nz : val a ≠ 𝟘 := fun eq => hn (val_equal eq)
    apply val_equal
    change val a * chartInv (val a) = 𝟙
    rw [chartInv_nonzero nz,mulI nz]
  conj_add _ _ := rfl
  conj_mul _ _ := rfl
  conj_conj _ := rfl
  one_ne_zero e := Fld.one_ne_zero (congrArg val e)
  dec a b := (Fld.dec (val a) (val b)).elim (fun e => .inl (val_equal e))
    (fun n => .inr (fun eq => n (congrArg val eq)))
  aniso a b h := by
    have eq : val a * (val a)† + val b * (val b)† = 𝟘 := by
      rw [value_fixed,value_fixed]
      exact congrArg val h
    have both := Fld.aniso _ _ eq
    exact ⟨val_equal both.1,val_equal both.2⟩
  pyth a b := by
    obtain ⟨z,hz⟩ := Fld.pyth (val a) (val b)
    obtain ⟨c,hc,p⟩ := (stable_iff F).mp st z
    change z*z† = val a * (val a)† + val b * (val b)† at hz
    rw [hz,value_fixed,value_fixed] at p
    exact ⟨⟨c,hc⟩,val_equal p⟩

#print axioms RealPart
#print axioms val
#print axioms value_fixed
#print axioms val_equal
#print axioms fixed_inverse
#print axioms realField
end Concise.FieldModel.PhaseGrowth
