import BWLocal

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {K L : X → X → X → Prop}
variable {g h A B E F G H J N R S T U V W Y Z : X}

def BWHit (Q : X → X → Prop) (e o p d j k E F t : X) : Prop :=
  ∃ x y R T U, BQCell Q e o p t x y ∧ IntrinsicSum Q x d R ∧
    am_mul Q e o j R T ∧ am_mul Q e o k y U ∧ BWMod Q e o p E F T U

def BWCount (Q : X → X → Prop) (e o p d j k E F N : X) : Prop :=
  ∃ l a s, am_mul Q e o p p l ∧ CountRead Q e o (BWHit Q e o p d j k E F) l a s ∧
    IntrinsicSum Q a e N

theorem bw_hit (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) :
    BWHit Q e o p d j k E F t ↔ BQHit Q e o p c t := by
  constructor
  · rintro ⟨x,y,R,T,U,cell,xr,jr,ky,test⟩
    obtain ⟨_,_,div⟩ := id cell
    exact ⟨x,y,cell,(bw_local w two en nn jn hd cube qd Ad aa he jf hp pn div.2.1 div.1 xr jr ky).mp test⟩
  rintro ⟨x,y,cell,hit⟩
  obtain ⟨_,_,div⟩ := id cell
  obtain ⟨R,xr⟩ := (an_group w).reversible.toProbeSum.total x d
  obtain ⟨T,jr,_⟩ := am_total w (ad_axis w jn) R
  obtain ⟨U,ky,_⟩ := am_total w (am_closed w jn (ad_axis w nn)) y
  exact ⟨x,y,R,T,U,cell,xr,jr,ky,(bw_local w two en nn jn hd cube qd Ad aa he jf
    hp pn div.2.1 div.1 xr jr ky).mpr hit⟩

theorem bw_read {I O : X → Prop} (same : ∀ t, I t ↔ O t)
    (read : CountRead Q e o I l a s) : CountRead Q e o O l a s := by
  intro S start next
  refine read S start ?_
  rintro x y j u k v hx h xy (⟨hit,jk,uv⟩|⟨miss,jk,uv⟩)
  · exact next x y j u k v hx h xy (.inl ⟨(same y).mp hit,jk,uv⟩)
  exact next x y j u k v hx h xy (.inr ⟨fun yes => miss ((same y).mpr yes),jk,uv⟩)

theorem bw_count (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (en : IntrinsicSum Q e n q)
    (nn : am_mul Q e o n n j) (jn : am_mul Q e o j n k)
    (hd : rc_count Q e o d) (cube : hs_cube Q e o d c)
    (qd : am_mul Q e o q d A) (Ad : am_mul Q e o A d J)
    (aa : IntrinsicSum Q A A H) (he : IntrinsicSum Q H E o) (jf : IntrinsicSum Q J F o)
    (hp : CountPrime Q e o p) (pn : ¬ SameRow Q p n) :
    BWCount Q e o p d j k E F N ↔ BQCount Q e o p c N := by
  have same := fun t => bw_hit (t:=t) w two en nn jn hd cube qd Ad aa he jf hp pn
  constructor
  · rintro ⟨l,a,s,pp,read,ae⟩
    exact ⟨l,a,s,pp,bw_read same read,ae⟩
  rintro ⟨l,a,s,pp,read,ae⟩
  exact ⟨l,a,s,pp,bw_read (fun t => (same t).symm) read,ae⟩

#print axioms BWHit
#print axioms BWCount
#print axioms bw_hit
#print axioms bw_read
#print axioms bw_count
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
