import RHRivalProduct

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

open Concise.ClaudeModel Concise.ClaudeModel.Fld
open Double

variable {F : Type} [Fld F]
variable {x y z i j k l m n u v p q r s t : Vec F} {a b c d : F}

/-- Read a proposed sum along a unit direction k. Its perpendicular
    l and the direction k-l see just one of two replacement inputs.
    Thus compatibility determines the reading at k. -/
theorem rival_coordinate (xyz : IntrinsicSum Double.rel x y z)
    (unit : h4 k k = 𝟙) : h4 z k = h4 x k + h4 y k := by
  let l := turn k
  let m := add k (scale (-𝟙) l)
  have ll : h4 l l = 𝟙 := (turn_reverse k k).trans unit
  have kl : h4 k l = 𝟘 := by
    change h4 k (turn k) = 𝟘
    fring [h4,h,turn]
  have lk := (h4_swap k l).trans ((congrArg Fld.conj kl).trans cj0)
  have nk : k ≠ zero4 := fun h => Double.origin.mpr h k unit
  have nl : l ≠ zero4 := fun h => Double.origin.mpr h l ll
  have dif (w : Vec F) : h4 w m + h4 w l = h4 w k := by
    change h4 w (add k (scale (-𝟙) l)) + _ = _
    rw [h4_add_right,h4_scale_right,cjN,cj1]
    fring
  have km := dif k
  rw [kl,add0,unit] at km
  have nm : m ≠ zero4 := fun h => Double.origin.mpr h k (Double.symmetric k m km)
  let u := scale (h4 x k) k
  let v := scale (h4 y k) (add k l)
  have uk : h4 u k = h4 x k := by unfold u; rw [h4_scale,unit,mul1]
  have vk : h4 v k = h4 y k := by unfold v; rw [h4_scale,h4_add,lk,add0,unit,mul1]
  have vl : h4 v l = h4 y k := by unfold v; rw [h4_scale,h4_add,kl,ll]; fring
  have ul : h4 u l = 𝟘 := by unfold u; rw [h4_scale,kl,Fld.mul_zero]
  have vm : h4 v m = 𝟘 := by
    have eq : h4 v m + h4 v l = 𝟘 + h4 v l := by
      rw [dif,vk,vl]
      fring
    exact ClaudeModel.add_right_cancel eq
  have um : h4 u m = h4 x k := by unfold u; rw [h4_scale,km,mul1]
  obtain ⟨T,g,t⟩ := xyz
  obtain ⟨w,uvw⟩ := g.total u v
  have blank : Origin Double.rel (zero4 : Vec F) := Double.origin.mpr rfl
  have zk := (same_h4 nk).mp (g.compatible (fun q => nk (Double.origin.mp q))
    ((same_h4 nk).mpr uk.symm) ((same_h4 nk).mpr vk.symm) t uvw)
  have wl := (same_h4 nl).mp (g.compatible (fun q => nl (Double.origin.mp q))
    ((same_h4 nl).mpr (ul.trans (h4_zero l).symm)) ((same_h4 nl).mpr rfl)
    uvw (g.zero blank v).1)
  have wm := (same_h4 nm).mp (g.compatible (fun q => nm (Double.origin.mp q))
    ((same_h4 nm).mpr rfl) ((same_h4 nm).mpr (vm.trans (h4_zero m).symm))
    uvw (g.zero blank u).2)
  rw [zk,← dif w,wm,um,wl,vl]

/-- In all four coordinates, the intrinsic sum has exactly the
    standard answer. -/
theorem rival_sum :
    IntrinsicSum Double.rel x y z ↔ z = add x y := by
  refine ⟨?_,fun eq => eq.symm ▸ rival_add x y⟩
  intro xyz
  have agree {k : Vec F} (kk : h4 k k = 𝟙) : h4 z k = h4 (add x y) k :=
    (rival_coordinate xyz kk).trans (h4_add x y k).symm
  have co (u : Vec F) :
      h4 u e4 = u.1.1 ∧ h4 u f4 = u.1.2 ∧
      h4 u (po,pe) = u.2.1 ∧ h4 u (po,pf) = u.2.2 := by
    refine ⟨?_,?_,?_,?_⟩ <;> fring [h4,h,e4,f4,po,pe,pf]
  have a := agree (k:=e4) Double.loop
  have b := agree (k:=f4) transverse
  have c := agree (k:=(po,pe)) (by fring [h4,h,po,pe])
  have d := agree (k:=(po,pf)) (by fring [h4,h,po,pf])
  exact veq (pair_eq ((co z).1.symm.trans (a.trans (co _).1))
      ((co z).2.1.symm.trans (b.trans (co _).2.1)))
    (pair_eq ((co z).2.2.1.symm.trans (c.trans (co _).2.2.1))
      ((co z).2.2.2.symm.trans (d.trans (co _).2.2.2)))

#print axioms rival_coordinate
#print axioms rival_sum
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
