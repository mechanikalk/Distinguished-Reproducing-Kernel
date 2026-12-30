import BXzInverse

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
variable {F G H I : X → X → Prop} {A B E J N : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ : X}
variable {R S T U V W Y Z : X → X → Prop}
variable {α β γ δ η θ ι κ μ ν ξ ρ σ τ υ φ χ ψ ω : X}

theorem bxz_on (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d)
    (hx : am_mul Q e o a x u) (rm : am_mul Q e o r m p) (bk : am_mul Q e o b k q)
    (on' : BUOn Q e o A B m k x) : BUOn Q e o E J p q u := by
  obtain ⟨y,s,pt,mx,sk⟩ := on'
  obtain ⟨v,by',_⟩ := am_total w (ad_axis w bk) y
  obtain ⟨t,bs,_⟩ := am_total w (ad_axis w bk) s
  exact ⟨v,t,bxz_point w ch hx by' pt,aq_quad w ch.2.2.2.1 mx rm hx bs,
    ag_distrib w sk bs bk by'⟩

/-- The sum of the three new abscissas is the new slope squared,
    also for repeated inputs. -/
theorem bxz_send (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d)
    (hx : am_mul Q e o a x u) (hy : am_mul Q e o a y v) (hz : am_mul Q e o a z t)
    (line : BULine Q e o A B x y z) : BULine Q e o E J u v t := by
  obtain ⟨m,k,i,j,hm,hk,atX,atY,atZ,xy,iz,mm⟩ := line
  obtain ⟨hr,_,rr,ra,_,bb,_⟩ := id ch
  obtain ⟨p,rm,_⟩ := am_total w (zr_axis w hr) m
  obtain ⟨q,bk,_⟩ := am_total w (ad_axis w bb) k
  obtain ⟨l,ai,_⟩ := am_total w (ad_axis w hx) i
  obtain ⟨s,aj,_⟩ := am_total w (ad_axis w hx) j
  exact ⟨p,q,l,s,zr_mul w hr hm rm,zr_mul w (zr_mul w hr (zr_mul w hr hr rr) ra) hk bk,
    bxz_on w ch hx rm bk atX,bxz_on w ch hy rm bk atY,bxz_on w ch hz rm bk atZ,
    ag_distrib w xy hx hy ai,ag_distrib w iz ai hz aj,aq_quad w rr mm rm rm aj⟩

theorem bxz_line (w : rw_marked Q e o f M D P)
    (ch : BXzScale Q e o A B E J r a b c d)
    (hx : am_mul Q e o a x u) (hy : am_mul Q e o a y v) (hz : am_mul Q e o a z t) :
    BULine Q e o A B x y z ↔ BULine Q e o E J u v t := by
  obtain ⟨s,l,m,n,p,inv,xx,_⟩ := bxz_inverse w ch
  exact ⟨bxz_send w ch hx hy hz,bxz_send w inv ((xx _ _).mp hx) ((xx _ _).mp hy)
    ((xx _ _).mp hz)⟩

#print axioms bxz_on
#print axioms bxz_send
#print axioms bxz_line
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
