import RHReach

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

variable {K L : X → X → X → Prop} {H J : X → X → Prop}

/-- A paired motion passes the mark test exactly when its graph, allowing
    any name of an output row, is selected by the compact table. -/
theorem root_selected (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ a b z, K a b z ↔ ac_compact Q e o a b z)
    (l' : ∀ a b z, L a b z ↔ ac_partner Q e o a b z)
    (pair : pmv_pair Q H J) :
    RootMotion Q e H ↔ TableSelected K (fun x y => ∃ z, H x z ∧ SameRow Q z y) := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  apply Iff.trans _ (hs_selected_iff w k' l' en _).symm
  constructor
  · intro h
    obtain ⟨i,⟨m,em,ii⟩,_,total,mul⟩ := root_data w h
    refine ⟨i,am_move w ii am_refl am_refl (an_unique w em en),?_⟩
    intro x y
    constructor
    · rintro ⟨z,xz,zy⟩
      exact am_move w (mul xz) am_refl am_refl zy
    intro xy
    obtain ⟨z,xz⟩ := total x
    exact ⟨z,xz,am_congr w (mul xz) xy am_refl am_refl⟩
  rintro ⟨i,ii,r⟩
  obtain ⟨u,eu,ui⟩ := (r e i).mpr (am_one_right w (ad_axis w ii))
  obtain ⟨v,iv,vn⟩ := (r i n).mpr ii
  have a : u = i := pin (rw_exact pin (ad_axis w ii)) ui
  have b : v = n := pin (rw_exact pin (an_axis w en).1) vn
  subst u
  subst v
  exact ⟨J,i,n,pair,eu,iv,(interchange_iff w).mpr en⟩

/-- A scalar with adjoint inverse preserves contacts under simultaneous
    application on both sides. -/
theorem norm_motion (w : rw_marked Q e o f M D P)
    (s : am_star Q e o i j) (ij : am_mul Q e o i j e) :
    sc_pair Q (am_mul Q e o i) (am_mul Q e o i) := by
  have ai := ad_axis w ij
  have aj := am_star_axis w (am_star_rev w s)
  have nz : ¬ SameRow Q i o := fun r => am_one_live w ((am_zero w ij).mpr (.inl r))
  have line : LineMotion Q (am_mul Q e o i) := by
    refine ⟨?_,?_,?_⟩
    · intro x
      obtain ⟨y,xy,_⟩ := am_total w ai x
      exact ⟨y,xy⟩
    · intro y
      obtain ⟨_,_,p,ei⟩ := (ra_axis w ai).resolve_left nz
      obtain ⟨x,xy⟩ := p.1.2.1 y
      exact ⟨x,am_of p ei xy⟩
    intro x y xy
    obtain ⟨_,_,p,_,u⟩ := xy.resolve_left (fun z => nz z.1)
    exact p.1.2.2 u
  refine ⟨line,line,?_⟩
  intro x y u v xu yv
  obtain ⟨t,vt,_⟩ := am_total w aj v
  have ty := am_congr w (am_compose w (am_reverse w ij) yv vt) am_one_left am_refl am_refl
  exact (am_adjoint w s xu (am_move w vt am_refl am_refl ty)).symm

/-- Even a simultaneous contact symmetry central on both tables can send
    the mark outside the generated lattice. Take a square root of a turn. -/
theorem outside_lattice (w : rw_marked Q e o f M D P) (hi : Turn Q e o i)
    (k' : ∀ a b z, K a b z ↔ ac_compact Q e o a b z)
    (l' : ∀ a b z, L a b z ↔ ac_partner Q e o a b z) :
    ∃ a, am_mul Q e o a a i ∧ am_mul Q e o a e a ∧
      sc_pair Q (am_mul Q e o a) (am_mul Q e o a) ∧
      hs_central K (am_mul Q e o a) ∧ hs_central L (am_mul Q e o a) ∧
      ¬ Phase Q e o K L a ∧ ¬ Generated Q e o K L a := by
  obtain ⟨a,ra,aa⟩ := rr_root w (turn_axis w hi)
  obtain ⟨j,_,ij,_,_⟩ := am_star_total w (turn_axis w hi)
  obtain ⟨b,_,ab,_,_⟩ := am_star_total w ra
  obtain ⟨p,prod,_⟩ := am_total w ra b
  have pp := aq_quad w aa (rr_square_star w aa ab ij) prod prod (turn_star w hi ij).2
  have ep := (an_order_two w pp).resolve_right
    (fun neg => am_one_live w (ro_proper w (ro_unit w).1 (rr_norm w ab prod) neg).1)
  have one := am_move w prod am_refl am_refl (am_rev ep)
  obtain ⟨ck,cl⟩ := (unit_central_both w k' l' ab).mp one
  have outside : ¬ Phase Q e o K L a := by
    rintro ⟨_,_,t,at',alt⟩
    obtain ⟨_,en,ii⟩ := hi
    apply an_no_real_root w en ii
    rcases alt with eq|neg
    · have self := am_star_move w at' am_refl (am_rev eq)
      exact ac_star_product w self self aa aa
    have prod' := am_move w one am_refl (am_star_congr w ab at' am_refl) am_refl
    exact an_self w (an_swap w (ag_distrib w neg aa prod' (am_zero_right w ra)))
  refine ⟨a,aa,am_one_right w ra,norm_motion w ab one,ck,cl,outside,?_⟩
  intro gen
  have ga := (phase_lattice w hi k' l' a).mp gen
  exact outside ((phase_unit w hi k' l').mpr ((unit_iff_norm w hi ga).mpr ⟨b,ab,one⟩))


/-- Existence of a frame and a root, with the same conclusion for every
    compatible choice of the frame move and either root orientation. -/
def OrbitLaws (Q : X → X → Prop) (e o f : X) (K L : X → X → X → Prop) : Prop :=
  (∃ M, pmx_map Q M ∧ M o e ∧ rw_step Q e f M) ∧
  (∃ H, RootMotion Q e H) ∧
  (∀ H J, pmv_pair Q H J →
    (RootMotion Q e H ↔ TableSelected K (fun x y => ∃ z, H x z ∧ SameRow Q z y)) ∧
    (RootMotion Q e H ↔ TableSelected L (fun x y => ∃ z, H x z ∧ SameRow Q z y))) ∧
  (∀ H, RootMotion Q e H →
    (∀ x, Visit H e x ↔ Phase Q e o K L x) ∧
    (∀ M, pmx_map Q M → M o e → rw_step Q e f M →
      ∀ x, Walk M H o x ↔ Generated Q e o K L x) ∧
    ∀ x y u v z, H x y → H y u → H u v → H v z →
      SameRow Q x z ∧ (¬SameRow Q x o → ¬SameRow Q x y ∧ ¬SameRow Q x u ∧ ¬SameRow Q x v)) ∧
  ∀ i, Turn Q e o i → ∃ a, am_mul Q e o a a i ∧ am_mul Q e o a e a ∧
    sc_pair Q (am_mul Q e o a) (am_mul Q e o a) ∧
    hs_central K (am_mul Q e o a) ∧ hs_central L (am_mul Q e o a) ∧
    ¬ Phase Q e o K L a ∧ ¬ Generated Q e o K L a

theorem orbit_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ a b z, K a b z ↔ ac_compact Q e o a b z)
    (l' : ∀ a b z, L a b z ↔ ac_partner Q e o a b z) :
    OrbitLaws Q e o f K L := by
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  obtain ⟨sym,m,oe,quiet,bridge,fe,step,grid⟩ := id w
  refine ⟨⟨M,m,oe,step⟩,root_exists w,?_,?_,fun _ hi => outside_lattice w hi k' l'⟩
  · intro H J pair
    have sel := root_selected w pin k' l' pair
    exact ⟨sel,sel.trans (hs_selected_both sol _)⟩
  intro H h
  obtain ⟨i,hi,ei,_⟩ := root_data w h
  refine ⟨fun _ => (visit_unit w pin h hi ei).trans (phase_unit w hi k' l').symm,?_,
    fun _ _ _ _ _ => root_period w h⟩
  intro N p a b x
  have wn : rw_marked Q e o f N D P := ⟨sym,p,a,quiet,bridge,fe,b,grid⟩
  exact (walk_lattice wn pin h hi ei).trans (phase_lattice w hi k' l' x).symm


/-- At a fixed recovered mark there are precisely two orientations.
    For paired motions this counts images of the mark. For the tables
    it counts graphs up to pointwise equivalence on the entire plane. -/
def OrientationLaws (Q : X → X → Prop) (e o : X) (K L : X → X → X → Prop) : Prop :=
  ∃ i j, ¬ SameRow Q i j ∧ IntrinsicSum Q i j o ∧ am_star Q e o i j ∧
    am_mul Q e o i j e ∧
    (∀ k, Turn Q e o k ↔ k = i ∨ k = j) ∧
    (∀ k, (∃ H, RootMotion Q e H ∧ H e k) ↔ Turn Q e o k) ∧
    ∀ R, (TableSelected K R ↔ TableSelected L R) ∧
      (TableSelected K R ↔
        (∀ x y, R x y ↔ am_mul Q e o i x y) ∨ (∀ x y, R x y ↔ am_mul Q e o j x y))

theorem orientation_laws (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (k' : ∀ a b z, K a b z ↔ ac_compact Q e o a b z)
    (l' : ∀ a b z, L a b z ↔ ac_partner Q e o a b z) :
    OrientationLaws Q e o K L := by
  obtain ⟨i,j,ne,neg,adj,inv,sel⟩ := hs_two_turns w k' l'
  have sol := rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,k',l'⟩)
  have ri := am_star_axis w adj
  have rj := am_star_axis w (am_star_rev w adj)
  have mark {a b : X} (ra : Aligned Q e a) (ab : am_mul Q e o a e b) : b = a :=
    pin (rw_exact pin ra) (am_congr w ab (am_one_right w ra) am_refl am_refl)
  have selected {a : X} (ra : Aligned Q e a)
      (s : TableSelected K (am_mul Q e o a)) : Turn Q e o a := by
    obtain ⟨n,en,_⟩ := (an_group w).inverse e
    obtain ⟨t,tt,g⟩ := (hs_selected_iff w k' l' en _).mp s
    have eq := mark ra ((g e t).mpr (am_one_right w (ad_axis w tt)))
    subst t
    exact ⟨n,en,tt⟩
  refine ⟨i,j,ne,neg,adj,inv,?_,?_,fun R => ⟨hs_selected_both sol R,sel R⟩⟩
  · intro k
    constructor
    · rintro ⟨n,en,kk⟩
      have s := (hs_selected_iff w k' l' en (am_mul Q e o k)).mpr ⟨k,kk,fun _ _ => Iff.rfl⟩
      have ek := am_one_right w (ad_axis w kk)
      rcases (sel _).mp s with left|right
      · exact .inl (mark ri ((left e k).mp ek))
      exact .inr (mark rj ((right e k).mp ek))
    rintro (rfl|rfl)
    · exact selected ri ((sel _).mpr (.inl (fun _ _ => Iff.rfl)))
    exact selected rj ((sel _).mpr (.inr (fun _ _ => Iff.rfl)))
  exact root_iff_turn w pin

#print axioms orientation_laws
#print axioms root_selected
#print axioms norm_motion
#print axioms outside_lattice
#print axioms orbit_laws
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint.RH
