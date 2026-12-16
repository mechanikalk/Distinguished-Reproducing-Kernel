import ReadingEntry

set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile

open NativeIncidenceDiagram (PointEncoded GaussianCode PointRapid PointRapidTo PointTends
  PointReached PointNatLE NormGraph LiteralPoint PositiveMark StableEquality RowPoint MetricLaws)
open NativeIncidencePlane (Numeral Conjugate Opposite Inverse Difference)
open PencilMoves (drawn_axis product_axis)
variable {Y : Type} {R : Y → Y → Prop} {l m j' p q t' u' v' w' : Y}
open PencilMoves (signed_axis gram_axis)
variable {B : X → X → X} {d g k s : X}

namespace ContactsTest
open Readings
open Probes
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)
variable {U V W T : X → X → Prop} {l₁ l₂ y₁ y₂ a₁ a₂ b₁ b₂ z₁ z₂ : X}
open Flow
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Seed.Root (associate distribute permute interchange)

/- Multiplication by a unit on the right preserves contacts. In the
   adjoint equation the inverse factor cancels on the second argument. -/
theorem rotated_mate (p : Spine Q e f o) (ac : Adjoint Q e f c d)
    (cd : Times Q e f c d e) (xc : Times Q e f x c u) (yc : Times Q e f y c v)
    (mate : Mate Q e x y) : Mate Q e u v := by
  refine ⟨product_axis xc,product_axis yc,?_⟩
  rcases mate.2.2 with ⟨ox,oy⟩ | hit
  · obtain rfl := p.pin ox
    obtain rfl := p.pin oy
    obtain rfl := p.incidence.rays.single xc (p.times_zero_left ac.radial)
    obtain rfl := p.incidence.rays.single yc (p.times_zero_left ac.radial)
    exact .inl ⟨p.origin,p.origin⟩
  exact .inr ((adjoint_evaluate p (ac.reverse p) xc (p.inverse_undo_right cd yc)).mp hit)

theorem rotated_shift (p : Spine Q e f o) (ac : Adjoint Q e f c d)
    (cd : Times Q e f c d e) (xc : Times Q e f x c u) (yc : Times Q e f y c v)
    (zc : Times Q e f z c w) (act : Seed.Shift Q e x y z) : Seed.Shift Q e u v w := by
  obtain ⟨k,mate,add⟩ := act
  obtain ⟨_,kc⟩ := p.product mate.2.1 ac.radial
  have plus := p.incidence.projective_plus p.moves
  exact ⟨_,rotated_mate p ac cd yc kc mate,(plus _ _ _).mpr
    (p.right_dist ((plus _ _ _).mp add) xc kc zc)⟩

/- The expression shifting zero by the mate of i has exactly the
   value j. The phase equations produce the contact, and the pencil
   rule gives uniqueness of the point on this radial. -/
theorem rotated_unit (h : FactorGeometry Q e f o)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) (sum : Plus Q e f i j o) (w : X) :
    (spinExpr .unit).Value Q e i w ↔ w=j := by
  have p := h.spine
  have ops := Seed.moves p.incidence p.moves
  have plus := p.incidence.projective_plus p.moves
  obtain ⟨_,jj⟩ := p.product ai.1 ai.1
  have ji := ((adjoint_conjugate p h.anchor ai).2.2 j ai.1).mpr
    ⟨_,jj,o,p.origin,p.right_dist sum ij jj (p.times_zero_left ai.1)⟩
  have ij' := p.symmetric ji
  have add := ops.commute p.origin (ops.plus_zero ai.1 p.origin)
  constructor
  · rintro ⟨z,y,hz,hy,u,mate,out⟩
    change y=i at hy
    subst y
    obtain rfl := p.pin hz
    have iu := mate.2.2.resolve_left (fun z => z.1 j ij')
    have ju : j=u := ((p.pencil ai.1 (fun z => z i ji) u).mpr mate.2.1).resolve_right
      (fun no => no ⟨i,ji,p.symmetric iu⟩)
    subst u
    exact p.incidence.single p.moves ((plus _ _ _).mp out) add
  · intro eq
    subst w
    exact ⟨o,i,p.origin,rfl,j,⟨ai.radial,ai.1,.inr ij'⟩,(plus _ _ _).mpr add⟩

theorem rotated_expr (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) (sum : Plus Q e f i j o)
    (a : Expr) (w : X) :
    (spinExpr a).Value Q e i w ↔ ∃ x, a.Value Q e i x ∧ Times Q e f x j w := by
  have p := h.spine
  have ji := ab ij
  induction a generalizing w with
  | zero =>
    constructor
    · intro hw
      have eq : w=o := p.pin hw
      subst w
      exact ⟨o,p.origin,p.times_zero_left ai.1⟩
    · rintro ⟨x,hx,xj⟩
      obtain rfl := p.pin hx
      obtain rfl := p.incidence.rays.single xj (p.times_zero_left ai.1)
      exact p.origin
  | unit =>
    apply (rotated_unit h ai ij sum w).trans
    constructor
    · rintro rfl
      exact ⟨e,rfl,p.unit_left ai.1⟩
    · rintro ⟨x,hx,xj⟩
      change x=e at hx
      subst x
      exact p.incidence.rays.single xj (p.unit_left ai.1)
  | imag =>
    constructor
    · intro hw
      change w=e at hw
      exact ⟨i,rfl,hw.symm ▸ ij⟩
    · rintro ⟨x,hx,xj⟩
      change x=i at hx
      subst x
      exact p.incidence.rays.single xj ij
  | shift a b ha hb =>
    constructor
    · rintro ⟨u,v,ua,vb,act⟩
      obtain ⟨x,ax,xj⟩ := (ha u).mp ua
      obtain ⟨y,by',yj⟩ := (hb v).mp vb
      have rw' : Radial Q e w := by
        obtain ⟨_,_,add⟩ := id act
        exact add.2.2.1
      obtain ⟨z,wi⟩ := p.product rw' ai.radial
      exact ⟨z,⟨x,y,ax,by',rotated_shift p ai ij (p.inverse_undo_right ji xj)
        (p.inverse_undo_right ji yj) wi act⟩,p.inverse_undo_right ij wi⟩
    · rintro ⟨z,⟨x,y,ax,by',act⟩,zj⟩
      obtain ⟨_,mate,add⟩ := id act
      obtain ⟨u,xj⟩ := p.product add.1 ai.1
      obtain ⟨v,yj⟩ := p.product mate.1 ai.1
      exact ⟨u,v,(ha u).mpr ⟨x,ax,xj⟩,(hb v).mpr ⟨y,by',yj⟩,
        rotated_shift p (ai.reverse p) ji xj yj zj act⟩

theorem rotated_printed (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) (sum : Plus Q e f i j o)
    (pr : Flow.Printed Q e i U) : Flow.Printed Q e i (Spin Q e j U) := by
  have mul := h.spine.incidence.projective_times h.spine.moves
  obtain ⟨Y,z,next,read,act⟩ := pr
  refine ⟨Y,z,next,fun k => spinExpr (read k),fun n y => ?_⟩
  constructor
  · rintro ⟨x,ux,xj⟩
    obtain ⟨k,run,v⟩ := (act n x).mp ux
    exact ⟨k,run,(rotated_expr h ab ai ij sum (read k) y).mpr ⟨x,v,(mul _ _ _).mp xj⟩⟩
  · rintro ⟨k,run,val⟩
    obtain ⟨x,v,xj⟩ := (rotated_expr h ab ai ij sum (read k) y).mp val
    exact ⟨x,(act n x).mpr ⟨k,run,v⟩,(mul _ _ _).mpr xj⟩

/- A unit factor keeps the very same squared norm of the difference.
   Thus all marked comparisons use their original certificates. -/
theorem rotated_near (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (ac : Adjoint Q e f c d) (cd : Times Q e f c d e) (xc : Times Q e f x c u)
    (yc : Times Q e f y c v) (near : Flow.Near Q e x y k) : Flow.Near Q e u v k := by
  have p := h.spine
  have plus := p.incidence.projective_plus p.moves
  have mul := p.incidence.projective_times p.moves
  obtain ⟨z,a,b,q,diff,⟨t,star,tz⟩,prod,pos,add⟩ := near
  have az := (conjugate_iff p h.anchor).mp ((projective_star_iff p).mp star)
  obtain ⟨w,zc⟩ := p.product az.radial ac.radial
  obtain ⟨w',dt⟩ := p.product ac.1 az.1
  have delta := p.right_dist ((plus _ _ _).mp diff) yc zc xc
  have aw := az.product p ac zc dt
  have ww := p.associate (ab dt) (ab (p.inverse_undo_right cd zc)) ((mul _ _ _).mp tz)
  exact ⟨w,a,b,q,(plus _ _ _).mpr delta,
    ⟨w',(projective_star_iff p).mpr (adjoint_conjugate p h.anchor aw),(mul _ _ _).mpr ww⟩,
    prod,pos,add⟩

theorem rotated_fast (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) (speed : Flow.FastGraph Q e U) :
    Flow.FastGraph Q e (Spin Q e j U) := by
  have mul := h.spine.incidence.projective_times h.spine.moves
  rintro n r s mn mr ms nr ns u v ⟨x,ux,xj⟩ ⟨y,uy,yj⟩ k plus
  exact rotated_near h ab (ai.reverse h.spine) (ab ij) ((mul _ _ _).mp xj)
    ((mul _ _ _).mp yj) (speed n r s mn mr ms nr ns x y ux uy k plus)

theorem spin (h : FactorGeometry Q e f o) (ab : Abelian Q e f)
    (ai : Adjoint Q e f i j) (ij : Times Q e f i j e) (sum : Plus Q e f i j o)
    (pr : Flow.Printed Q e i U) (speed : Flow.FastGraph Q e U) :
    Flow.Printed Q e i (Spin Q e j U) ∧ Flow.FastGraph Q e (Spin Q e j U) :=
  ⟨rotated_printed h ab ai ij sum pr,rotated_fast h ab ai ij speed⟩

#print axioms rotated_mate
#print axioms rotated_shift
#print axioms rotated_unit
#print axioms rotated_expr
#print axioms rotated_printed
#print axioms rotated_near
#print axioms rotated_fast
#print axioms spin

end ContactsTest
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State

