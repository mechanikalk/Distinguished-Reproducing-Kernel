import BCuCount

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
variable {F G H I : X → X → Prop} {A B E J N R S T U V W Y Z : X} {C H' I' : X → Prop} {h g : X} {R' S' T' : X → X → X → Prop} {a₁ b₁ c₁ d₁ k₁ m₁ n₁ r₁ x₁ y₁ z₁ u₁ v₁ t₁ p₁ q₁ s₁ : X}

/-- Count the remaining affine cells and add the size of the entire
    cube, including its empty vertex. No coefficient enters this test. -/
def BCuTrace (Q : X → X → Prop) (e o A B n : X) (G : X → X → Prop) (p a : X) : Prop :=
  ∃ m c r N T, am_mul Q e o p p m ∧ CountRead Q e o (BVLeft Q e o A B p G) m c r ∧
    IntrinsicSum Q c n N ∧ IntrinsicSum Q e p T ∧ IntrinsicSum Q N a T

theorem bcu_trace (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (hh : rc_count Q e o h) (hp : CountPrime Q e o p) (keep : ¬ CountDvd Q e o p h)
    (pp : am_mul Q e o p p m) (read : CountRead Q e o (BVLeft Q e o A B p G) m c r)
    (grid : BUCount Q e o A B p N) (cn : IntrinsicSum Q c n N) :
    BCuTrace Q e o A B n G p a ↔ BUCoeff Q e o A B h p a := by
  have grp := an_group w
  have plus := grp.reversible.toProbeSum.total
  obtain ⟨U,_,hU,uniq⟩ := bu_count w hA hB hp
  obtain ⟨T,ep⟩ := plus e p
  obtain ⟨v,pv,nv⟩ := bu_prime w hp (count_move w hU (uniq p N am_refl grid)) grid keep ep
  constructor
  · rintro ⟨m₁,d,s,W,Y,sq,other,dn,ep',wa⟩
    have cd := (count_read_unique w (T:=BVLeft Q e o A B p G) (U:=BVLeft Q e o A B p G)
      (fun _ _ _ _ ts => ⟨fun hit => bv_left_move w hit ts,
        fun hit => bv_left_move w hit (am_rev ts)⟩) read other
      (am_congr w pp sq am_refl am_refl)).1
    have nw := grp.single ((ag_rows w cd am_refl am_refl).mp cn) dn
    exact bu_move w pv am_refl
      (grp.cancel ((ag_rows w nw am_refl am_refl).mp nv) wa (grp.single ep ep'))
  intro pa
  exact ⟨m,c,r,N,T,pp,read,cn,ep,
    (ag_rows w am_refl (bu_unique w (bu_law w hA hB hh) pv pa) am_refl).mp nv⟩

/-- One exception mask works at every input and every depth. -/
def BCuReading (Q : X → X → Prop) (e o A B h g n : X) (G : X → X → Prop) : Prop :=
  (∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p g →
    (∃ a, BCuTrace Q e o A B n G p a) ∧
    ∀ a, BCuTrace Q e o A B n G p a ↔ BUCoeff Q e o A B g p a) ∧
  BOData Q e o (BUCoeff Q e o A B g) ∧ BUCoeff Q e o A B g e e ∧
  BBEdges Q e o g (BCuTrace Q e o A B n G) (BUCoeff Q e o A B g) ∧
  ∀ I, BOData Q e o I → I e e → BBEdges Q e o g (BCuTrace Q e o A B n G) I →
    BOAgree Q e o I (BUCoeff Q e o A B g) ∧
    ∀ j, rc_count Q e o j → (BOFades Q e o I j ↔ BOFades Q e o (BUCoeff Q e o A B h) j)

theorem bcu_reading (w : rw_marked Q e o f M D P)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (ht : rc_count Q e o t) (nt : ¬ SameRow Q t o) (th : am_mul Q e o t h g)
    (counts : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p t →
      ∃ m c r N, am_mul Q e o p p m ∧ CountRead Q e o (BVLeft Q e o A B p G) m c r ∧
        BUCount Q e o A B p N ∧ IntrinsicSum Q c n N) : BCuReading Q e o A B h g n G := by
  obtain ⟨hh,⟨_,two,_,bh⟩,_⟩ := (bu_mask w hA hB).2 h mask
  have hg := count_mul w ht hh th
  have law := bu_law w hA hB hg
  have src := bu_data w law
  have label : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p g →
      ∀ a, BCuTrace Q e o A B n G p a ↔ BUCoeff Q e o A B g p a := by
    intro p hp pg a
    obtain ⟨_,_,_,_,pp,read,grid,cn⟩ := counts p hp
      (fun pt => pg (cd_trans w pt ⟨h,hh,th⟩))
    exact bcu_trace w hA hB hg hp pg pp read grid cn
  have existsLabel : ∀ p, CountPrime Q e o p → ¬ CountDvd Q e o p g →
      ∃ a, BCuTrace Q e o A B n G p a := by
    intro p hp pg
    obtain ⟨a,pa⟩ := src.1 p hp.1 hp.2.1
    exact ⟨a,(label p hp pg a).mpr pa⟩
  have edges : BBEdges Q e o g (BCuTrace Q e o A B n G) (BUCoeff Q e o A B g) := by
    intro p m b x y z hp hm _ pm bx my stride
    exact ⟨fun pg => bu_omit w law hp pg ⟨m,hm,pm⟩ bx,fun pg a trace =>
      be_column_multiple w law hp pg ((label p hp pg a).mp trace) hm pm bx my stride⟩
  refine ⟨fun p hp pg => ⟨existsLabel p hp pg,label p hp pg⟩,src,bu_start am_refl am_refl,edges,?_⟩
  intro I out one other
  have same := bb_unique w out src one (bu_start am_refl am_refl) existsLabel other edges
  refine ⟨same,?_⟩
  intro j hj
  obtain ⟨H,path⟩ := bo_supply (F := BUCoeff Q e o A B g) hj
  exact (bo_replace w out src same path am_refl).trans
    ((bo_replace w src src (fun i _ _ hi ni => src.2.2 i i _ _ hi ni am_refl)
      path am_refl).symm.trans (be_finite w hA hB (be_one w hA hB) two hh bh ht nt th j).symm)

#print axioms BCuTrace
#print axioms bcu_trace
#print axioms BCuReading
#print axioms bcu_reading
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
