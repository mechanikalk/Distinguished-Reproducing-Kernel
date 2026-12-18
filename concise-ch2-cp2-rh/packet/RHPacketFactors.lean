import RHPacketSchur

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {w e o f a b c d i j k l m n p q r s t u v x y z : X}

variable {K L : X → X → X → Prop} {g h : X}
variable {sign : Bool} {A B C U V W : X × X}
variable {ι : Type} {α β : ι} {I : ι → Prop}
variable {H : (ι → X → Prop) → X → Prop} {Y : ι → X × X}

variable {F G J T : ι → ι → X → Prop} {R S : ι → X → Prop}

/-- Resolve each vector in the frame supplied by the incidence data.
    The three scalar readings determine the entire compact pairing. -/
theorem packet_features (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (axis : ∀ i, I i → Aligned Q e (Y i).1) :
    ∃ R S T, PacketVector Q e I R ∧ PacketVector Q e I S ∧ PacketVector Q e I T ∧
      ∀ i j a b c d t, I i → I j →
        PacketOuter Q e o R i j a → PacketOuter Q e o S i j b → PacketOuter Q e o T i j c →
        IntrinsicSum Q b c d → IntrinsicSum Q a d t → hs_form Q e o true (Y i) (Y j) t := by
  let col (A : X × X) (i : ι) := hs_form Q e o true (Y i) A
  have vec (A : X × X) (ra : Aligned Q e A.1) : PacketVector Q e I (col A) :=
    ⟨fun i hi => hs_total w true (axis i hi) ra (Y i).2 A.2,fun _ _ _ p => hs_axis w p,
      fun _ _ _ _ p q => hs_unique w p q⟩
  have read {i : ι} {a b c : X} (hi : I i)
      (x : col (e,o) i a) (y : col (o,e) i b) (z : col (o,f) i c) :
      a = (Y i).1 ∧ hp_coords Q e o f (a,b,c) (Y i).2 := by
    obtain ⟨u,v,uv⟩ := hp_resolve w (axis i hi) (Y i).2
    obtain ⟨r,s,t⟩ := hs_basis_read w true uv am_refl am_refl
    have eq := pin (rw_exact pin (axis i hi)) (hs_unique w x r)
    have ey := pin (rw_exact pin uv.1.2.1) (hs_unique w y s)
    have ez := pin (rw_exact pin uv.1.2.2) (hs_unique w z t)
    cases ey
    cases ez
    exact ⟨eq,eq.symm ▸ uv⟩
  refine ⟨_,_,_,vec (e,o) am_unit,vec (o,e) (am_null w),vec (o,f) (am_null w),?_⟩
  rintro i j a b c d t hi hj ⟨x,u,l,xi,uj,ul,xl⟩ ⟨y,v,m,yi,vj,vm,ym⟩
    ⟨z,r,n,zi,rj,rn,zn⟩ bc ad
  obtain ⟨ex,Xi⟩ := read hi xi yi zi
  obtain ⟨eu,Yj⟩ := read hj uj vj rj
  have star : hp_correct Q e o true (l,m,n) (u,v,r) :=
    ⟨v,r,am_star_rev w ul,am_star_rev w vm,am_star_rev w rn,am_refl,am_refl⟩
  cases ex
  cases eu
  exact hp_expansion w Xi Yj star xl ym zn bc ad

/-- Multiplication entry by entry by the compact Gram matrix preserves
    positivity at arbitrary finite size. All three summands use the same
    input matrix. -/
theorem packet_factor (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (sum : IndexSum Q o I H) (axis : ∀ i, I i → Aligned Q e (Y i).1)
    (one : ∀ i j a b, I i → I j → F i j a → F i j b → SameRow Q a b)
    (af : ∀ i j a, I i → I j → F i j a → Aligned Q e a)
    (pos : PacketPositive Q e o I H F) :
    PacketPositive Q e o I H (PacketProduct Q e o (fun i j => hs_form Q e o true (Y i) (Y j)) F) := by
  obtain ⟨R,S,T,r,s,t,combine⟩ := packet_features w pin axis
  let tail (i j : ι) (d : X) := ∃ b c, PacketOuter Q e o S i j b ∧
    PacketOuter Q e o T i j c ∧ IntrinsicSum Q b c d
  have last := packet_distribute (T:=tail) w pin sum one af (packet_weight w sum pos s)
    (packet_weight w sum pos t) (fun _ _ b c _ _ _ x y z => ⟨b,c,x,y,z⟩)
  refine packet_distribute w pin sum one af (packet_weight w sum pos r) last ?_
  rintro i j a _ u hi hj first ⟨b,c,h,k,l⟩ ad
  exact combine i j a b c _ u hi hj first h k l ad

#print axioms packet_features
#print axioms packet_factor
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
