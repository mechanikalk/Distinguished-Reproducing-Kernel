import BYkGap
import BYkIsolate
import BGeRows
import BCeWide
import BVOutside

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

/-- Keep the same complement V in both readings. Only the quotient
    argument of the marked part is varied. P and R below are signed rows. -/
theorem byk_force (w : rw_marked Q e o f M D P)
    (data : BOData Q e o H) (alt : BOData Q e o R)
    (coeff : BOData Q e o F) (weight : BYjWeight Q e o F)
    (hd : rc_count Q e o d) (nd : ¬ SameRow Q d o)
    (blank : ∀ q t, CountPrime Q e o q → CountDvd Q e o q d → F q t → SameRow Q t o)
    (hk : rc_count Q e o k)
    (wide : BVOutside Q e o (fun p => ∃ t, F p t ∧
      ∀ q u, am_mul Q e o p p q → am_mul Q e o k t u → Within Q e o q u))
    (old : BCrSmall Q e o H)
    (base : BOData Q e o V) (out : BOData Q e o W)
    (left : BGeAdd Q e o V (BDsPass Q e o H F) H)
    (right : BGeAdd Q e o V (BDsPass Q e o R F) W)
    (small : BCrSmall Q e o W)
    (ha : H d a) (hb : R d b) : SameRow Q a b := by
  have plus := (an_group w).reversible.toProbeSum.total
  obtain ⟨l,hl,dd⟩ := cd_mul w hd hd
  obtain ⟨i,hi,lk⟩ := cd_mul w hl hk
  obtain ⟨j,ii⟩ := plus i i
  have hj := count_add w hi hi ii
  obtain ⟨m,jm⟩ := plus j e
  have hm := rc_succ hj jm
  have nm := roc_live w hj jm
  obtain ⟨r,hr,one⟩ := byk_term w data old m hm nm
  obtain ⟨s,hs,two⟩ := byk_term w out small m hm nm
  obtain ⟨c,hc,late⟩ := bb_middle_after w hr hs
  obtain ⟨p,_,hp,_,⟨g,hg,_,cg⟩,t,ft,high⟩ := bv_witness w (bv_join w (bce_after w hc) wide)
  have ht := (weight p t hp.1 hp.2.1 ft).1
  obtain ⟨n,hn,dp⟩ := cd_mul w hd hp.1
  have nn := aq_live w dp nd hp.2.1
  have pn := divisor_within w hp.1 nn ⟨d,hd,aq_comm w dp (cd_axis w hp.1)⟩
  obtain ⟨rn,sn,_⟩ := late n (within_trans w ⟨g,hg,cg⟩ pn)
  obtain ⟨u,nu⟩ := base.1 n hn nn
  obtain ⟨x,nx⟩ := data.1 n hn nn
  obtain ⟨y,ny⟩ := out.1 n hn nn
  obtain ⟨a',na⟩ := (bds_data w data coeff).1 n hn nn
  obtain ⟨b',nb⟩ := (bds_data w alt coeff).1 n hn nn
  obtain ⟨α,ta,_⟩ := am_total w (cd_axis w ht) a
  obtain ⟨β,tb,_⟩ := am_total w (cd_axis w ht) b
  have aa := byk_isolate w data coeff weight hd nd hp dp blank ft ha ta na
  have bb := byk_isolate w alt coeff weight hd nd hp dp blank ft hb tb nb
  obtain ⟨ξ,mx,_⟩ := am_total w (cd_axis w hm) x
  obtain ⟨η,my,_⟩ := am_total w (cd_axis w hm) y
  obtain ⟨q,_,mt⟩ := cd_mul w hm ht
  obtain ⟨z,_,sq⟩ := cd_mul w hn hn
  obtain ⟨ζ,zz⟩ := plus z z
  exact byk_round w hm ht (data.2.1 d a hd nd ha) (alt.2.1 d b hd nd hb) ta tb
    ((ag_rows w am_refl aa am_refl).mp (left n u a' x hn nn nu na nx))
    ((ag_rows w am_refl bb am_refl).mp (right n u b' y hn nn nu nb ny))
    mx my (one n x ξ z hn nn rn nx mx sq) (two n y η z hn nn sn ny my sq) zz mt
    (byk_gap w hd hk dd lk ii jm hp ht dp sq zz mt high)

#print axioms byk_force
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
