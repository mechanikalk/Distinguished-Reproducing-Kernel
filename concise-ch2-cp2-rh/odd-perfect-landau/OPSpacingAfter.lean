import OPSpacingFamily

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d g h i j k l m n p q r s t u v x y z : X}


/-- After both lists have been specified there is one group with
    actual pairs and triples. Either every one of its returns is
    prime or one remaining prime divides every distance product. -/
theorem op_spacing_after (w : rw_marked Q e o f M D P) (two : IntrinsicSum Q e e d) :
    ∀ b T A C j L z V v m i y (E R B : X → Prop), rc_count Q e o b → Smaller Q e o d T →
    (∀ p, R p → ∃ q, OPChorusEntry Q e o d b T A C j L z V v p q ∧
        ∀ c, CountPrime Q e o c → CountDvd Q e o c q → Smaller Q e o m c ∧ ¬ E c) →
    OPNestAvoid Q e o d b R i → OPRowProduct Q e o B i y → (∀ c, B c → CountPrime Q e o c) →
    ∃ p q S Y, R p ∧ OPChorusHit Q e o d j L z p q ∧ OPRowProduct Q e o S T Y ∧
      (∀ a, S a → OPNestRead Q e o d b a q ∧ Smaller Q e o v a) ∧
      OPSpacingFamily Q e o d b S q ∧
      ((SameRow Q q e ∧ ∀ x n, OPSpacingAt Q e o d b S x n → CountPrime Q e o n) ∨
       ∃ c, CountPrime Q e o c ∧ Smaller Q e o m c ∧ Within Q e o c L ∧
        CountDvd Q e o c q ∧ (¬ E c) ∧ (¬ B c) ∧
        (∀ h r s, OPSpacingPair Q e o d b S h r s → CountDvd Q e o c r) ∧
        ∀ h k r s, OPSpacingTriangle Q e o d b S h k r s → CountDvd Q e o c r) := by
  intro b T A C j L z V v m i y E R B hb dt pick avoid rows primes
  obtain ⟨p,q,S,Y,rp,hit,prod,_,split,each⟩ :=
    op_sift_after w two b T A C j L z V v m i y E R B hb pick avoid rows primes
  have keep : ∀ a, S a → OPNestRead Q e o d b a q ∧ Smaller Q e o v a := by
    intro a sa
    obtain ⟨ha,va,x,u,n,hx,bx,dx,xa,xx,ue,aq,_⟩ := each a sa
    exact ⟨⟨ha,hit.1,x,u,n,hx,bx,dx,xa,xx,ue,aq⟩,va⟩
  have fam := op_spacing_family w two hb hit.1 prod dt (fun a sa => (keep a sa).1)
  refine ⟨p,q,S,Y,rp,hit,prod,keep,fam,?_⟩
  rcases split with qe|⟨c,hc,mc,cl,cq,miss,other⟩
  · exact .inl ⟨qe,fun x n hx => (fam.2.2.2.2 x n hx).mpr qe⟩
  exact .inr ⟨c,hc,mc,cl,cq,miss,other,
    fun h r s pair => cd_trans w cq (fam.2.2.1 h r s pair).1.2.1,
    fun h k r s tri => cd_trans w cq (fam.2.2.2.1 h k r s tri).1.2.1⟩

#print axioms op_spacing_after
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
