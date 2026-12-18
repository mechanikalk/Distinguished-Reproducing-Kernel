import RHNineRead

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Nine

variable {s : Bool} {k x y a : Pt}

/-- The test pair O,J agrees along I. Agreement along a for the
    same pair forces the second coordinate of a to vanish. -/
theorem nine_axis : CalAxis (E s) I a ↔ a.2 = F.z := by
  constructor
  · rintro (full|incl)
    · exact congrArg Prod.snd (nine_full.mp full)
    rcases Decidable.em (a = O) with eq|live
    · exact congrArg Prod.snd eq
    have same := (nine_read live).mp (incl O J (nine_i.mpr rfl))
    exact (dot_j a).symm.trans ((dot_comm J a).trans
      (same.symm.trans ((dot_comm a O).trans (dot_zero a))))
  intro hz
  rcases Decidable.em (a = O) with eq|live
  · exact .inl (nine_full.mpr eq)
  right
  intro u v agree
  apply (nine_read live).mpr
  unfold dot
  rw [hz,nine_i.mp agree] <;> rfl

/-- At the blank, CalMove allows every move, exactly as the zero
    functional does. At every other point use the directional reading. -/
theorem nine_move : CalMove (E s) O k x y ↔ dot k x = dot k y := by
  constructor
  · intro mov
    rcases Decidable.em (k = O) with rfl|live
    · exact (dot_zero x).trans (dot_zero y).symm
    exact (nine_read live).mp (mov (fun row => live (nine_row.mp row)))
  intro eq nz
  exact (nine_read (fun ko => nz (nine_row.mpr ko))).mpr eq

/-- Each nonzero residue is its own multiplicative inverse. -/
theorem nine_adjust (b d c : F) (live : c ≠ F.z) :
    plus b (times (times c (plus d (neg b))) c) = d := by
  cases c with
  | z => exact (live rfl).elim
  | p => cases b <;> cases d <;> rfl
  | m => cases b <;> cases d <;> rfl

/-- Use q=(d,d) in both cases, with d the target value. If y has
    zero second coordinate, retain the first coordinate of x. Otherwise
    choose the second coordinate of p to supply the missing amount. -/
theorem nine_path (x y : Pt) :
    ∃ q t p, dot I q = dot x y ∧ dot q t = dot x y ∧
      dot p t = dot x y ∧ dot p y = dot x y := by
  let d := dot x y
  let q : Pt := (d,d)
  rcases Decidable.em (y.2 = F.z) with cz|live
  · let p : Pt := (x.1,d)
    refine ⟨q,J,p,dot_i q,(dot_comm q J).trans (dot_j q),
      (dot_comm p J).trans (dot_j p),?_⟩
    change plus (times x.1 y.1) (times d y.2) = plus (times x.1 y.1) (times x.2 y.2)
    rw [cz,times_zero d,times_zero x.2]
  let b := times d y.1
  let p : Pt := (d,times y.2 (plus d (neg b)))
  exact ⟨q,I,p,dot_i q,(dot_comm q I).trans (dot_i q),
    (dot_comm p I).trans (dot_i p),nine_adjust b d y.2 live⟩

theorem nine_value :
    CalValue (CalAxis (E s)) (E s) I O x y a ↔ a = axis (dot x y) := by
  constructor
  · rintro ⟨ax,q,t,p,aq,it,qp,ty,px⟩
    have first : a.1 = dot x y := calc
      a.1 = dot I a := (dot_i a).symm
      _ = dot I q := nine_move.mp aq
      _ = dot q I := dot_comm I q
      _ = dot q t := nine_move.mp it
      _ = dot t q := dot_comm q t
      _ = dot t p := nine_move.mp qp
      _ = dot p t := dot_comm t p
      _ = dot p y := nine_move.mp ty
      _ = dot y p := dot_comm p y
      _ = dot y x := nine_move.mp px
      _ = dot x y := dot_comm y x
    exact Prod.ext first (nine_axis.mp ax)
  rintro rfl
  obtain ⟨q,t,p,iq,qt,pt,py⟩ := nine_path x y
  exact ⟨nine_axis.mpr rfl,q,t,p,nine_move.mpr ((dot_i _).trans iq.symm),
    nine_move.mpr ((dot_comm q I).trans (iq.trans qt.symm)),
    nine_move.mpr ((dot_comm t q).trans (qt.trans (pt.symm.trans (dot_comm p t)))),
    nine_move.mpr (pt.trans py.symm),
    nine_move.mpr ((dot_comm y p).trans (py.trans (dot_comm x y)))⟩

#print axioms nine_axis
#print axioms nine_move
#print axioms nine_adjust
#print axioms nine_path
#print axioms nine_value
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH.Nine
