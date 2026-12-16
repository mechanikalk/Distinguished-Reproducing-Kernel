import OrbitRiseRatio

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitGrowth
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Plus Times Grid Origin)
open MotionTest Fibres ContactsTest Readings Probes

variable {X : Type} {K : X → X → X → Prop} {e f o : X}


open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open PencilMoves (product_axis zero_axis)
variable {Q : X → X → Prop} {a b c d i j k t u v w x y z : X}
variable {D M N : X → X → Prop}


open ReversalAxis Release
variable {S : X → Prop} {n l : Nat} {d' u' v' x' y' : X}

/-- A relation indexed by stages suffices. No choice of an infinite
    sequence of representatives, and no equality test on X, is needed. -/
theorem escape (p : Spine Q e f o) (R : Nat → X → Prop)
    (all : ∀ n, ∃ z, R n z)
    (apart : ∀ n l, n<l → ∀ z w, R n z → R l w → ¬ SameRow Q z w)
    (fs : Release.Batch S) (N : Nat) :
    ∃ n z, N ≤ n ∧ R n z ∧ ∀ t, S t → ¬ SameRow Q z t := by
  obtain ⟨U,fin,eq⟩ := fs
  have aux : ∀ N : Nat, ∃ n z, N ≤ n ∧ R n z ∧ ∀ t, U t → ¬ SameRow Q z t := by
    refine fin (fun V => ∀ N : Nat, ∃ n z, N ≤ n ∧ R n z ∧ ∀ t, V t → ¬ SameRow Q z t) ?_ ?_
    · intro N
      obtain ⟨z,h⟩ := all N
      exact ⟨N,z,Nat.le_refl N,h,fun _ ht => False.elim ht⟩
    intro V a ih N
    obtain ⟨n,z,le,rz,fresh⟩ := ih N
    rcases row_dec p z a with same|ne
    · obtain ⟨l,w,lt,rw,free⟩ := ih (n+1)
      refine ⟨l,w,Nat.le_trans le (Nat.le_of_lt lt),rw,?_⟩
      rintro t (ht|rfl)
      · exact free t ht
      exact fun hw => apart n l lt z w rz rw (fun i => (same i).trans (hw i).symm)
    refine ⟨n,z,le,rz,?_⟩
    rintro t (ht|rfl)
    · exact fresh t ht
    exact ne
  obtain ⟨n,z,le,h,no⟩ := aux N
  exact ⟨n,z,le,h,fun t ht => no t ((eq t).mp ht)⟩

/-- An actual fresh diagonal emission at every stage. -/
theorem shift (r : ReturnsAt K e f o) (n : Nat) :
    ∃ w t, Growth.Stage K n w ∧ K w w t ∧ Growth.Stage K (n+1) t ∧
      ¬ Growth.Stage K n t ∧ Adjoint (Links K) e f t t := by
  have expand := Release.expands (datum_full r.datum) (show Agree K K from fun _ _ _ => Iff.rfl)
  obtain ⟨_,_,w,t,sw,no,seen,_⟩ := expand _ (Release.enumerated (History.stage_listed r n))
    ⟨o,History.retained r n⟩
  have kt := seen.2.2.2
  exact ⟨w,t,sw,kt,.inr ⟨w,w,sw,sw,kt⟩,no,norm_square_fixed r.spine (Temperature.diagonal r kt).1⟩

/-- A fresh diagonal label below any fixed resolution supplies a motion
    outside any given finite list of images of an off-axis point. -/
theorem thermal_escape (r : ReturnsAt K e f o) (ad : Adjoint (Links K) e f x y)
    (ne : x≠y) (nr : ¬ Radial (Links K) e a) (fs : Release.Batch S) (N : Nat) :
    ∃ n w t u v c z, N ≤ n ∧ Growth.Stage K n w ∧ K w w t ∧
      Growth.Stage K (n+1) t ∧ ¬ Growth.Stage K n t ∧
      Temperature.Vanishes K e f t ∧
      (∀ m, NativeIncidencePlane.Numeral (Links K) e f N m → ¬ History.Visible K e f m t) ∧
      Plus (Links K) e f t x u ∧ Plus (Links K) e f t y v ∧ Times (Links K) e f c v u ∧
      UnitFactor (Links K) e f c ∧ c≠e ∧
      Corresponds (TurnSecond (Links K) e f c) K K ∧ Transport K (TurnSecond (Links K) e f c) ∧
      TurnSecond (Links K) e f c a z ∧ ∀ j, S j → ¬ SameRow (Links K) z j := by
  obtain ⟨p,_,ab,_⟩ := Release.geometry r
  let R := fun (n : Nat) (z : X) => ∃ w t u v c, Growth.Stage K n w ∧ K w w t ∧
    Growth.Stage K (n+1) t ∧ ¬ Growth.Stage K n t ∧
    Plus (Links K) e f t x u ∧ Plus (Links K) e f t y v ∧ Times (Links K) e f c v u ∧
    UnitFactor (Links K) e f c ∧ c≠e ∧ TurnSecond (Links K) e f c a z
  have all (n : Nat) : ∃ z, R n z := by
    obtain ⟨w,t,sw,k,st,no,ft⟩ := shift r n
    obtain ⟨u,v,c,tx,ty,cv,unit,h⟩ := ratio_at p ab ad ne ft
    obtain ⟨z,az⟩ := (rotation r unit).1.1.1 a
    exact ⟨z,w,t,u,v,c,sw,k,st,no,tx,ty,cv,unit,h,az⟩
  have apart : ∀ n l, n<l → ∀ z w, R n z → R l w → ¬ SameRow (Links K) z w := by
    rintro n l lt z w ⟨_,t,_,_,c,_,_,st,_,tx,ty,cv,_,h,az⟩
      ⟨_,d,_,_,b,_,_,_,no,dx,dy,bv,_,_,aw⟩ same
    obtain rfl := detect r nr az aw same
    obtain rfl := ratio_injective p h tx ty cv dx dy bv
    exact no (Growth.later lt st)
  obtain ⟨n,z,le,⟨w,t,u,v,c,sw,k,st,no,tx,ty,cv,unit,h,az⟩,fresh⟩ := escape p R all apart fs N
  exact ⟨n,w,t,u,v,c,z,le,sw,k,st,no,Temperature.emitted r k,
    fun _ num seen => no (Growth.later le (History.visible_old r num st seen)),
    tx,ty,cv,unit,h,(rotation r unit).1,(rotation r unit).2,az,fresh⟩

#print axioms escape
#print axioms shift
#print axioms thermal_escape
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.OrbitGrowth
