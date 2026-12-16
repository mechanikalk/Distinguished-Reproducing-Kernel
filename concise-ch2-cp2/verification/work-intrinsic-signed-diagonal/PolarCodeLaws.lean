import PolarCodeOps

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw Rows
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

/-- The return alone supplies the entire field law list. Equality of
    codes means agreement on every possible label. No representative
    function on the axis enters the statement. -/
theorem polar_code_laws (r : ReturnsAt K e f o) :
    let p := r.spine
    let same := polar_code_eq (Q:=Links K) (e:=e)
    let zero := polar_code_zero p
    let one := polar_code_one (Links K) e
    let add := polar_code_add p
    let mul := polar_code_mul p
    let neg := polar_code_neg p
    let inv := polar_code_inv p
    let star := polar_code_star p
    let norm := fun a => mul a (star a)
    (∀ a b c, same (add (add a b) c) (add a (add b c))) ∧
    (∀ a b, same (add a b) (add b a)) ∧
    (∀ a, same (add a zero) a) ∧
    (∀ a, same (add a (neg a)) zero) ∧
    (∀ a b c, same (mul (mul a b) c) (mul a (mul b c))) ∧
    (∀ a b, same (mul a b) (mul b a)) ∧
    (∀ a, same (mul a one) a) ∧
    (∀ a b c, same (mul a (add b c)) (add (mul a b) (mul a c))) ∧
    (∀ a, ¬same a zero → same (mul a (inv a)) one) ∧
    (∀ a b, same (star (add a b)) (add (star a) (star b))) ∧
    (∀ a b, same (star (mul a b)) (mul (star a) (star b))) ∧
    (∀ a, same (star (star a)) a) ∧
    ¬same one zero ∧
    (∀ a b, same a b ∨ ¬same a b) ∧
    (∀ a b, same (add (norm a) (norm b)) zero → same a zero ∧ same b zero) ∧
    (∀ a b, ∃ c, same (norm c) (add (norm a) (norm b))) ∧
    same (inv zero) zero := by
  intro p same zero one add mul neg inv star norm
  let Q := Links K
  have anc : Anchor Q e := (Release.geometry r).2.1
  have ab : Abelian Q e f := (Release.geometry r).2.2.1
  have op := Seed.moves p.incidence p.moves
  have E := polar_code_one_read Q e
  have Z := polar_code_zero_read p
  have sa {A B : polar_code_carrier Q e} {x y : X} (ax : A.val x) (byy : B.val y) :
      ∃ z, (add A B).val z ∧ Plus Q e f x y z := by
    obtain ⟨_,_,az,_⟩ := (add A B).property
    exact ⟨_,az,(polar_code_add_read p ax byy).mp az⟩
  have sm {A B : polar_code_carrier Q e} {x y : X} (ax : A.val x) (byy : B.val y) :
      ∃ z, (mul A B).val z ∧ Times Q e f x y z := by
    obtain ⟨_,_,az,_⟩ := (mul A B).property
    exact ⟨_,az,(polar_code_mul_read p ax byy).mp az⟩
  have sj {A : polar_code_carrier Q e} {x : X} (ax : A.val x) :
      ∃ z, (star A).val z ∧ Adjoint Q e f x z := by
    obtain ⟨_,_,az,_⟩ := (star A).property
    exact ⟨_,az,(polar_code_star_read p ax).mp az⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,fun h => p.arithmetic.distinct
    ((polar_code_iff E Z).mp h),polar_code_dec p,?_,?_,polar_code_inv_zero p⟩
  · intro A B C
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,_,b,_⟩ := B.property
    obtain ⟨_,_,c,_⟩ := C.property
    obtain ⟨_,u,xy⟩ := sa a b
    obtain ⟨_,v,yz⟩ := sa b c
    obtain ⟨_,l,lhs⟩ := sa u c
    obtain ⟨_,t,rhs⟩ := sa a v
    exact (polar_code_iff l t).mpr (p.plus_assoc xy yz lhs rhs)
  · intro A B
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,_,b,_⟩ := B.property
    obtain ⟨_,u,xy⟩ := sa a b
    exact ⟨_,u,(polar_code_add_read p b a).mpr (op.commute p.origin xy)⟩
  · intro A
    obtain ⟨_,ra,a,_⟩ := A.property
    exact ⟨_,(polar_code_add_read p a Z).mpr (op.plus_zero ra p.origin),a⟩
  · intro A
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,_,n,_⟩ := (neg A).property
    exact ⟨_,(polar_code_add_read p a n).mpr ((polar_code_neg_read p a).mp n),Z⟩
  · intro A B C
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,_,b,_⟩ := B.property
    obtain ⟨_,_,c,_⟩ := C.property
    obtain ⟨_,u,xy⟩ := sm a b
    obtain ⟨_,v,yz⟩ := sm b c
    obtain ⟨_,l,lhs⟩ := sm u c
    obtain ⟨_,t,rhs⟩ := sm a v
    exact (polar_code_iff l t).mpr (p.mul_assoc xy yz lhs rhs)
  · intro A B
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,_,b,_⟩ := B.property
    obtain ⟨_,u,xy⟩ := sm a b
    exact ⟨_,u,(polar_code_mul_read p b a).mpr (ab xy)⟩
  · intro A
    obtain ⟨_,ra,a,_⟩ := A.property
    exact ⟨_,(polar_code_mul_read p a E).mpr (p.unit_right ra),a⟩
  · intro A B C
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,_,b,_⟩ := B.property
    obtain ⟨_,_,c,_⟩ := C.property
    obtain ⟨_,s,yz⟩ := sa b c
    obtain ⟨_,u,xy⟩ := sm a b
    obtain ⟨_,v,xz⟩ := sm a c
    obtain ⟨_,t,prod⟩ := sm a s
    exact ⟨_,t,(polar_code_add_read p u v).mpr (p.left_dist yz xy xz prod)⟩
  · intro A nz
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,_,i,_⟩ := (inv A).property
    have m := (polar_code_inv_read p a (fun h => nz ((polar_code_iff a Z).mpr h))).mp i
    exact ⟨_,(polar_code_mul_read p a i).mpr (ab m),E⟩
  · intro A B
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,_,b,_⟩ := B.property
    obtain ⟨_,u,ja⟩ := sj a
    obtain ⟨_,v,jb⟩ := sj b
    obtain ⟨_,s,xy⟩ := sa a b
    obtain ⟨_,t,uv⟩ := sa u v
    exact ⟨_,(polar_code_star_read p s).mpr (ja.add p jb xy uv),t⟩
  · intro A B
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,_,b,_⟩ := B.property
    obtain ⟨_,u,ja⟩ := sj a
    obtain ⟨_,v,jb⟩ := sj b
    obtain ⟨_,s,xy⟩ := sm a b
    obtain ⟨_,t,uv⟩ := sm u v
    exact ⟨_,(polar_code_star_read p s).mpr (ja.product p jb xy (ab uv)),t⟩
  · intro A
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,u,ja⟩ := sj a
    exact ⟨_,(polar_code_star_read p u).mpr (ja.reverse p),a⟩
  · intro A B eq
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,_,b,_⟩ := B.property
    obtain ⟨_,u,ja⟩ := sj a
    obtain ⟨_,v,jb⟩ := sj b
    obtain ⟨_,s,na⟩ := sm a u
    obtain ⟨_,t,nb⟩ := sm b v
    obtain ⟨l,w,st⟩ := sa s t
    have hz : Origin Q l := ((polar_code_iff w Z).mp eq).symm ▸ p.origin
    obtain ⟨az,bz⟩ := anisotropic p ja jb na nb st hz
    exact ⟨(polar_code_iff a Z).mpr (p.pin az),(polar_code_iff b Z).mpr (p.pin bz)⟩
  · intro A B
    obtain ⟨_,_,a,_⟩ := A.property
    obtain ⟨_,_,b,_⟩ := B.property
    obtain ⟨_,u,ja⟩ := sj a
    obtain ⟨_,v,jb⟩ := sj b
    obtain ⟨_,s,na⟩ := sm a u
    obtain ⟨_,t,nb⟩ := sm b v
    obtain ⟨_,w,st⟩ := sa s t
    obtain ⟨c,_,jc,mc⟩ := square_sum p anc ⟨_,_,ja,na⟩ ⟨_,_,jb,nb⟩ st
    have cc : (polar_code_of c jc.radial).val c := rfl
    exact ⟨_,_,(polar_code_mul_read p cc ((polar_code_star_read p cc).mpr jc)).mpr mc,w⟩

#print axioms polar_code_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.PolarCode
