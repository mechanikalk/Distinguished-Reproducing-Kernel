import BYpQuery
import BYpRoom
import BCeCover
import BYdCell
import BYoResponse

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

/-- At a positive index a the prime fixes N = p(a+1)-1. Use a²
    for the comparison in the original total's units. -/
def BYpRead (Q : X → X → Prop) (e o A B p i : X) (F G : X → X → Prop)
    (a N v k : X) : Prop :=
  rc_count Q e o N ∧ ¬ SameRow Q N o ∧ Within Q e o a N ∧
  (∃ r b, rc_count Q e o r ∧ IntrinsicSum Q r e p ∧
    am_mul Q e o p a b ∧ IntrinsicSum Q b r N) ∧
  am_mul Q e o a a k ∧ BMvRead Q e o A B p i F G N v

/-- A detected change must be exactly the stride total. Even the
    insertion used for the test need not be an integral or rational point. -/
theorem byp_effect (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (data : BOData Q e o G) (hi : rc_count Q e o i)
    (hp : CountPrime Q e o p)
    (read : BYpRead Q e o A B p i F G a N v k) (hk : rc_count Q e o k)
    (atp : BKAt Q e o G N p z)
    (hit : BYpHit Q e o A B p i F G N v k x y) : ¬ Box Q e o z k := by
  obtain ⟨hn,nn,_,_,_,orig⟩ := read
  have old := orig
  obtain ⟨c,s,_,_,_,_,_,⟨m,pp,scan⟩,_⟩ := old
  obtain ⟨t,u,δ,cell,alt,ud,large⟩ := hit
  have yes : ¬ ¬ BVLeft Q e o A B p F t := by
    intro no
    have also := (byd_skip w hp ⟨m,pp,scan⟩ cell no).mpr alt
    have vu := (byd_supply w data hp hi ⟨m,pp,scan⟩ hn nn).2 _ _ orig also
    have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
    have dz := (an_group w).cancel ud (zero u).2 vu
    exact large ⟨o,rc_null am_refl,⟨k,hk,(zero k).1⟩,.inl dz⟩
  have pos := cell
  obtain ⟨g,b,⟨l,le,div⟩,gp,bp,_⟩ := pos
  obtain ⟨d,_,_,⟨q,hq,dq⟩,_,single⟩ :=
    (bq_grid w hp.1 hp.2.1 pp).2 g b div.2.1 div.1 gp bp
  have dt := single t g b am_refl am_refl ⟨l,le,div⟩
  have hl : rc_count Q e o l := by
    obtain ⟨hb,hg,_,_,pb,lg⟩ := div
    exact count_add w (count_mul w hp.1 hb pb) hg lg
  have ht := rc_succ hl le
  have left : BVLeft Q e o A B p F t :=
    ⟨(bu_decide w hA hB hp ht).resolve_right (fun no => yes (fun hit => no hit.1)),
      fun mark => yes (fun hit => hit.2 mark)⟩
  have seen : BQSeen Q e o (BVLeft Q e o A B p F) m t :=
    ⟨ht,roc_live w hl le,⟨q,hq,(ag_rows w dt am_refl am_refl).mp dq⟩,left⟩
  have taken := byd_take w data hi hp hn nn atp pp scan cell seen orig
  have zd := (an_group w).cancel (taken.2 u alt) ud am_refl
  exact fun box => large (bo_box w zd box)

/-- For a surviving cell, the endpoint and base reading exist before
    the comparison. Every oversized stride has a detecting insertion. -/
theorem byp_read (w : rw_marked Q e o f M D P)
    (data : BOData Q e o G) (hi : rc_count Q e o i) (hp : CountPrime Q e o p)
    (pp : am_mul Q e o p p m) (scan : CountRead Q e o (BVLeft Q e o A B p F) m c s)
    (cell : BVCell Q e o p x y t) (seen : BQSeen Q e o (BVLeft Q e o A B p F) m t)
    (ha : rc_count Q e o a) (na : ¬ SameRow Q a o) (aa : am_mul Q e o a a k)
    (orig : BOTotal Q e o G a u) :
    ∃ N v δ, BYpRead Q e o A B p i F G a N v k ∧ BKAt Q e o G N p δ ∧ am_mul Q e o p u δ ∧
      (¬ Box Q e o δ k → BYpHit Q e o A B p i F G N v k x y) := by
  obtain ⟨q,pq⟩ := (an_group w).reversible.toProbeSum.total p p
  obtain ⟨l,_,ql⟩ := cd_mul w (count_add w hp.1 hp.1 pq) ha
  obtain ⟨N,δ,hn,nn,an',_,endN,atp,pu⟩ := byo_at w data hp.1 hp.2.1 ha na pq ql orig
  obtain ⟨v,base⟩ := (byd_supply w data hp hi ⟨m,pp,scan⟩ hn nn).1
  obtain ⟨⟨z,alt⟩,all⟩ := byd_take w data hi hp hn nn atp pp scan cell seen base
  exact ⟨N,v,δ,⟨hn,nn,an',endN,aa,base⟩,atp,pu,fun big => ⟨t,z,δ,cell,alt,all z alt,big⟩⟩

#print axioms BYpRead
#print axioms byp_effect
#print axioms byp_read
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
