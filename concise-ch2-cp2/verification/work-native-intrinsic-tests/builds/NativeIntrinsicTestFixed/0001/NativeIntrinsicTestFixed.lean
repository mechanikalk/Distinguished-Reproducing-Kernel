import NativeIntrinsicTestRay

/-! Fixing all scalar norms fixes both signed readings on their domains, in the given order of multiplication. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity
open NativeIncidenceDiagram (Area Scale Stretch Volume SignedVolume)
open Flow (Positive Ball End Later)
open Projective (Mark)
open NativeIncidencePlane (Origin Radial Grid Plus Times Opposite Difference Conjugate)
open AreaLaw
open PencilMoves (gram_axis zero_axis cancel_factor)
open NativeIncidencePlane (Numeral Inverse Pairing)
open PencilMoves (drawn_axis product_axis)
open NativeIncidencePlane (Same Corner AddPoint Power KernelGraph Bit Both EitherBit)
variable {X : Type} {Q P : X → X → Prop}
variable {e f g i j k x y z w o a b c r s t u v l : X}

open Projective (quadrance spread metric)
variable {U V W : X → X → Prop} {n q : X}
variable {A B K L : X → X → X → Prop} {S : X → X → Prop}

variable {M N D : X → X → Prop}

theorem square_diagonal (p : Spine Q e f o) (anc : Anchor Q e) (d : Bridge Q Q D)
    (de : D e e) (fix : ∀ {a}, SquareValue Q e f a → D a a)
    (sign : Bool) (k : Projective.form Q e sign x x z) : D z z := by
  obtain ⟨_,_,_,unique⟩ := form_value p sign x x
  obtain rfl := unique _ k
  obtain ⟨a,g,sum⟩ := k
  have da := fix (diagonal_square p anc g)
  obtain ⟨u,du⟩ := d.left z
  have m : Projective.form Q e sign x x u := by
    refine ⟨a,g,?_⟩
    cases sign
    · exact (carry_minus p p d de de da du).mp sum
    exact (carry_plus p p d de de da du).mp sum
  exact unique _ m ▸ du

theorem square_metric (p : Spine Q e f o) (anc : Anchor Q e) (d : Bridge Q Q D)
    (de : D e e) (fix : ∀ {a}, SquareValue Q e f a → D a a)
    (sign : Bool) (m : Projective.metric Q e sign x y q t) : D q q ∧ D t t := by
  obtain ⟨_,_,_,only⟩ := metric_on_domain p anc (reading_domain p m)
  obtain ⟨rfl,rfl⟩ := only _ _ m
  obtain ⟨b,dn,r,inv,a,j,u,star,c,norm,mul,add⟩ := m
  have times := p.incidence.projective_times p.moves
  have db : D b b := by
    obtain ⟨_,l,_,s,g⟩ := dn
    have dl := square_diagonal p anc d de fix sign l
    have ds := square_diagonal p anc d de fix sign s
    obtain ⟨w,dw⟩ := d.left b
    have gw := (carry_times p p d de dl ds dw).mp g
    exact p.incidence.rays.single ((times _ _ _).mp gw) ((times _ _ _).mp g) ▸ dw
  have dc : D c c := fix ⟨a,u,(conjugate_iff p anc).mp ((projective_star_iff p).mp star),
    (times _ _ _).mp norm⟩
  obtain ⟨_,dr⟩ := d.left r
  obtain ⟨_,dt⟩ := d.left t
  obtain ⟨_,dq⟩ := d.left q
  obtain ⟨qeq,teq⟩ := only _ _ ⟨b,dn,_,(carry_inverse p p d de db dr).mp inv,
    a,j,u,star,c,norm,(carry_times p p d de dc dr dt).mp mul,
    (carry_minus p p d de de dt dq).mp add⟩
  exact ⟨qeq ▸ dq,teq ▸ dt⟩

#print axioms square_diagonal
#print axioms square_metric
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
