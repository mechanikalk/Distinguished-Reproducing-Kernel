import BSzOffset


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

/-- At p times the number of cube vertices, the jump of the remaining
    double total is the signed label plus the square of the depth.
    The count c is taken after removing this very list of corners. -/
def BSzGrid (Q : X → X → Prop) (e o A B h s t : X) (V W G : X → X → Prop) (p : X) : Prop :=
  ∃ b c r N a u d m x, am_mul Q e o p p b ∧ CountRead Q e o (BVLeft Q e o A B p V) b c r ∧
    BUCount Q e o A B p N ∧ IntrinsicSum Q c t N ∧ BUCoeff Q e o A B h p a ∧
    IntrinsicSum Q e p u ∧ IntrinsicSum Q N a u ∧ am_mul Q e o s s d ∧
    am_mul Q e o p t m ∧ ¬ BSzStop Q e o W m ∧ BSzStop Q e o (BInPass Q e o W) m ∧
    BOThin Q e o (BSzKeep Q e o (BInPass Q e o W) (fun _ y => SameRow Q y d)) ∧
    G m x ∧ IntrinsicSum Q a d x ∧
    BInJump Q e o (BSzRest Q e o W G) m x ∧
    ∀ y, BInJump Q e o (BSzRest Q e o W G) m y ↔ IntrinsicSum Q a d y

theorem bsz_grid (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B) (mask : BUMask Q e o A B h)
    (path : BInStack Q e o (BUCoeff Q e o A B h) s G)
    (stack : BInStack Q e o (BAOnes Q e) s W)
    (pow : rpow_at Q e o n s t) (hp : CountPrime Q e o p)
    (grid : BCuGrid Q e o A B h t V p) : BSzGrid Q e o A B h s t V W G p := by
  obtain ⟨keep,b,c,r,N,pp,read,card,ct,_⟩ := grid
  have law := bu_reading w hA hB mask
  have one : BUCoeff Q e o A B h e e := bu_start am_refl am_refl
  have fac := bsp_factor_base w (bu_law w hA hB ((bu_mask w hA hB).2 h mask).1)
  obtain ⟨_,ee,_,div⟩ := ((bu_mask w hA hB).2 h mask).2.1
  have omitted := cd_move w div ((an_group w).single ee two) am_refl
  have blank : BUCoeff Q e o A B h n o := bu_at w prime (.inl ⟨omitted,am_refl⟩) (am_null w)
  have diff : ¬ SameRow Q n p := fun np => keep (cd_move w omitted np am_refl)
  obtain ⟨a,pa⟩ := law.1.1 p hp.1 hp.2.1
  obtain ⟨u,ep⟩ := (an_group w).reversible.toProbeSum.total e p
  have start : BORepeat Q e o (BUCoeff Q e o A B h) o (BUCoeff Q e o A B h) :=
    bo_begin am_refl
  have label := (law.2.2.2 o _ start).2.2.1 p N u u a hp keep card ep
    ((rc_add_zero w am_refl).mpr am_refl) pa
  obtain ⟨ht,nt⟩ := tally_input w ((multiplicity_power w prime pow n).1 am_refl)
  obtain ⟨hs,out⟩ := bin_layer w law.1 path
  obtain ⟨d,hd,ss⟩ := cd_mul w hs hs
  obtain ⟨m,hm,pt⟩ := cd_mul w hp.1 ht
  have nm := aq_live w pt hp.2.1 nt
  obtain ⟨x,mx⟩ := out.1 m hm nm
  have ad := bsz_square w law.1 one fac prime blank hp diff pa path pow pt ss mx
  have data := (bin_layer w (ba_ones w) stack).2
  obtain ⟨l,tl⟩ := data.1 t ht nt
  have le := (bin_threshold w two prime (ba_ones w) am_refl stack pow).1.2 l tl
  obtain ⟨more,jump⟩ := bsz_escape w stack out ht nt tl
    (fun lo => am_one_live w (am_trans (am_rev le) lo)) hp pt mx
  refine ⟨b,c,r,N,a,u,d,m,x,pp,read,card,ct,pa,ep,label,ss,pt,more,
    bsz_next w stack prime pow hp diff pt,bsz_offset w stack hd,mx,ad,jump,?_⟩
  intro y
  have ne := fun eq => hp.2.2.1 (factor_one w hp.1 ht (am_move w pt am_refl am_refl eq)).1
  have rest : BSzRest Q e o W G m x :=
    ⟨o,x,.inr ⟨more,am_refl⟩,mx,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1⟩
  exact (bin_jump_iff w (bsz_rest w data out) hm nm ne rest).trans
    ⟨fun xy => (ag_rows w am_refl am_refl xy).mp ad,fun ay => (an_group w).single ad ay⟩

theorem bsz_cube (w : rw_marked Q e o f M D P)
    (two : IntrinsicSum Q e e n) (prime : CountPrime Q e o n)
    (hA : Whole Q e o A) (hB : Whole Q e o B)
    (mask : BUMask Q e o A B h) (nh : ¬ SameRow Q h o)
    (path : BInStack Q e o (BUCoeff Q e o A B h) s G)
    (stack : BInStack Q e o (BAOnes Q e) s W)
    (cube : BCuList Q e o A B i V) (it : IntrinsicSum Q i e t) (pow : rpow_at Q e o n s t) :
    BVOutside Q e o (BSzGrid Q e o A B h s t V W G) := by
  obtain ⟨_,g,_,_,_,hg,ng,all,_⟩ := bcu_output w hA hB mask nh cube it
  exact ⟨g,hg,ng,fun p hp pg => bsz_grid w two prime hA hB mask path stack pow hp (all p hp pg)⟩

#print axioms BSzGrid
#print axioms bsz_grid
#print axioms bsz_cube
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
