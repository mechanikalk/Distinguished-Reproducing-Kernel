import ReturnCubicLineData


set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.FieldModel Concise.FieldModel.Base
open Concise.FieldModel.Ordered

variable {F : Type} [Base F]

/-- The norm on a line parallel to the rational axis is a depressed cubic. -/
def cu_pol (d a : F) := a*a*a + -(d*a + d*a + d*a)

theorem cu_pol_norm (a b c : F) :
    cu_norm (a,b,c) = (b*b*b + b*b*b) + ((c*c*c + c*c*c) + (c*c*c + c*c*c))
      + cu_pol (b*c+b*c) a := by
  dsimp only [cu_norm,cu_mul,cu_adj,cu_pol]
  bring_nf

/-- The opposite inequality to monotonicity bounds both end points. -/
theorem cu_window (s : Total F) {a z d : F}
    (down : pos (d+d+d + -(a*a + a*z + z*z))) : pos (d+d+d+d + -(a*a)) := by
  let B := d+d+d + -(a*a + a*z + z*z)
  let t := d+d+d+d + -(a*a)
  have h : pos B := down
  have eq : t+t+t = (B+B)+(B+B) + (a+z+z)*(a+z+z) := by
    unfold t B
    bring_nf
  have h3 : pos (t+t+t) := by
    rw [eq]
    exact pos_add _ _ (pos_add _ _ (pos_add _ _ h h) (pos_add _ _ h h)) (pos_square _)
  rcases s.total t with g|g
  · exact g
  have m : pos (-t + -t) := pos_add _ _ g g
  have hz : -t = Base.zero := pos_cancel _ _ g (pos_add _ _ h3 m)
    (show -t + (t+t+t+(-t + -t)) = Base.zero by bring_nf)
  have ee := congrArg Neg.neg hz
  rw [neg_neg,neg_zero] at ee
  change pos t
  rw [ee]
  exact nn_zero

/-- A product of two squares controls the cubic inside that interval. -/
theorem cu_dominance (s : Total F) {u d a : F}
    (gap : pos (u*u + -((d+d+d+d)*d*d)))
    (bound : pos (d+d+d+d + -(a*a))) :
    pos (u*u + -(cu_pol d a * cu_pol d a)) := by
  have e : u*u + -(cu_pol d a * cu_pol d a) =
      (u*u + -((d+d+d+d)*d*d)) + (d+d+d+d + -(a*a))*((a*a + -d)*(a*a + -d)) := by
    unfold cu_pol
    bring_nf
  rw [e]
  exact pos_add _ _ gap (s.mul bound (pos_square _))

theorem cu_discriminant (b c : F) :
    let d := b*c+b*c
    let u := (b*b*b + b*b*b) + ((c*c*c + c*c*c) + (c*c*c + c*c*c))
    pos (u*u + -((d+d+d+d)*d*d)) := by
  let x := b*b*b + b*b*b
  let y := (c*c*c + c*c*c) + (c*c*c + c*c*c)
  intro d u
  have cross : (d+d+d+d)*d*d = x*y+x*y+y*x+y*x := by
    unfold x y d
    bring_nf
  rw [cross]
  change pos ((x+y)*(x+y) + -(x*y+x*y+y*x+y*x))
  rw [show (x+y)*(x+y) + -(x*y+x*y+y*x+y*x) = (x + -y)*(x + -y) by bring_nf]
  exact pos_square _

/-- A nonzero nonnegative norm stays nonnegative after adding one.
    The difference controls both end points if it has the wrong sign. -/
theorem cu_increase (s : Total F) {u d a : F}
    (gap : pos (u*u + -((d+d+d+d)*d*d)))
    (start : pos (u + cu_pol d a)) (ne : u + cu_pol d a ≠ Base.zero) :
    pos (u + cu_pol d (Base.one+a)) := by
  let z := Base.one+a
  rcases s.total (u + cu_pol d z) with done|back
  · exact done
  have down : pos (d+d+d + -(a*a+a*z+z*z)) := by
    rw [show d+d+d + -(a*a+a*z+z*z) = (u+cu_pol d a) + -(u+cu_pol d z) by
      unfold z cu_pol
      bring_nf]
    exact pos_add _ _ start back
  rcases s.total u with p|p
  · have flip : pos (d+d+d + -(z*z+z*a+a*a)) := by
      rw [show z*z+z*a+a*a = a*a+a*z+z*z by bring_nf]
      exact down
    exact prod_dominates s p (cu_dominance s gap (cu_window s flip))
  have test : pos ((-u)*(-u) + -((-cu_pol d a)*(-cu_pol d a))) := by
    rw [show (-u)*(-u) + -((-cu_pol d a)*(-cu_pol d a)) =
        u*u + -(cu_pol d a * cu_pol d a) by bring_nf]
    exact cu_dominance s gap (cu_window s down)
  have bad := prod_dominates s p test
  rw [← neg_add_distrib] at bad
  exact (ne (opposite_zero start bad)).elim

#print axioms cu_pol
#print axioms cu_pol_norm
#print axioms cu_window
#print axioms cu_dominance
#print axioms cu_discriminant
#print axioms cu_increase
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
