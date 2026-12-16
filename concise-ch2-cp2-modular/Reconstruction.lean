import Geometry
import Opposites

run_cmd ProofLoader.load "Reconstruction"

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane Generation
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Concise.NativeIncidencePlane (Origin Radial Same)

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}
variable {H : X × X × X}

def hp_add (Q : X → X → Prop) (A B C : X × X × X) :=
  IntrinsicSum Q A.1 B.1 C.1 ∧ IntrinsicSum Q A.2.1 B.2.1 C.2.1 ∧
    IntrinsicSum Q A.2.2 B.2.2 C.2.2

theorem hp_add_total (w : rw_marked Q e o f M D P) (A B : X × X × X) :
    ∃ C, hp_add Q A B C := by
  have g := an_group w
  obtain ⟨i,s₀⟩ := g.reversible.toProbeSum.total A.1 B.1
  obtain ⟨j,s₁⟩ := g.reversible.toProbeSum.total A.2.1 B.2.1
  obtain ⟨k,s₂⟩ := g.reversible.toProbeSum.total A.2.2 B.2.2
  exact ⟨(i,j,k),s₀,s₁,s₂⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

def hp_smul (Q : X → X → Prop) (e o l : X) (A U : X × X × X) :=
  am_mul Q e o l A.1 U.1 ∧ am_mul Q e o l A.2.1 U.2.1 ∧ am_mul Q e o l A.2.2 U.2.2

theorem hp_coords_scale (w : rw_marked Q e o f M D P)
    (tp : hp_coords Q e o f T p) (mt : hp_smul Q e o m T Z)
    (ms : am_mul Q e o m p s) : hp_coords Q e o f Z s := by
  obtain ⟨h,v,tf,sum⟩ := tp
  obtain ⟨j,mv,_⟩ := am_total w (ad_axis w ms) v
  exact ⟨⟨am_closed w mt.1 h.1,am_closed w mt.2.1 h.2.1,am_closed w mt.2.2 h.2.2⟩,
    j,am_compose w mt.2.2 tf mv,ag_distrib w sum mt.2.1 mv ms⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C T U : X × X × X}

/-- The negative sign gives the open ball precisely at positive affine
    diagonals. A nonzero diagonal alone also admits exterior points. -/
theorem hs_ball (w : rw_marked Q e o f M D P) (h : hs_pair Q e o false e x e x r) :
    rball Q e o x ↔ ro_positive Q e o r := by
  obtain ⟨a,b,xx,ab,eb⟩ := (hs_affine w).mp h
  have ar := an_swap w (ro_back w eb (an_swap w ab))
  constructor
  · rintro ⟨i,p,d,pos,sum⟩
    have ad := (ag_rows w (ap_unique w p xx) am_refl am_refl).mp sum
    exact ro_pos_transfer w pos ((an_group w).cancel ad ar am_refl)
  exact fun pos => ⟨a,xx,r,pos,ar⟩

end

section
variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

/-- Preserve every test while adding other names for output rows. -/
theorem hs_exact_saturate {H J : X → X → Prop} (p : pmv_pair Q H J) :
    pmv_pair Q (fun x u => ∃ v, H x v ∧ SameRow Q v u) J := by
  refine ⟨⟨?_,?_,?_⟩,p.2.1,?_⟩
  · intro i
    obtain ⟨j,ij⟩ := p.1.1 i
    exact ⟨j,j,ij,fun _ => Iff.rfl⟩
  · intro j
    obtain ⟨i,ij⟩ := p.1.2.1 j
    exact ⟨i,j,ij,fun _ => Iff.rfl⟩
  · rintro i j ⟨a,ia,aj⟩ k
    apply (p.1.2.2 ia k).trans
    constructor
    · rintro ⟨b,kb,ba⟩
      exact ⟨b,kb,fun t => (ba t).trans (aj t)⟩
    rintro ⟨b,kb,bj⟩
    exact ⟨b,kb,fun t => (bj t).trans (aj t).symm⟩
  rintro i j r s ⟨a,ia,ar⟩ js hit
  exact (ar s).mp (p.2.2 ia js hit)

/-- Coordinate-free substitution in the scalar and output slots. -/
theorem hs_exact_alias (cd : SameRow Q c d) (yz : SameRow Q y z)
    (mul : am_mul Q e o c x y) : am_mul Q e o d x z := by
  rcases mul with ⟨co,yo⟩|⟨H,J,p,ec,xy⟩
  · exact .inl ⟨fun t => (cd t).symm.trans (co t),fun t => (yz t).symm.trans (yo t)⟩
  exact .inr ⟨_,J,hs_exact_saturate p,⟨c,ec,cd⟩,⟨y,xy,yz⟩⟩

end

section
variable {X : Type} {Q : X → X → Prop}
variable {e o c d x y z u v a b : X} {K L : X → X → X → Prop}

theorem hs_exact_id (Q : X → X → Prop) : pmv_pair Q Eq Eq := by
  have line : LineMotion Q Eq :=
    ⟨fun i => ⟨i,rfl⟩,fun i => ⟨i,rfl⟩,by rintro _ _ rfl _; exact Iff.rfl⟩
  exact ⟨line,line,by rintro _ _ _ _ rfl rfl h; exact h⟩

theorem hs_exact_name (h : SameRow Q x y) : am_mul Q e o e x y :=
  hs_exact_alias (fun _ => Iff.rfl) h (.inr ⟨Eq,Eq,hs_exact_id Q,rfl,rfl⟩)

end

section


/-- A candidate dual table from one ternary relation. There are no
    named points, arithmetic operations or geometry in the input.
    Correctness on admitted tables is a separate theorem. -/
def hs_dual {X : Type} (K : X → X → X → Prop) (x y z : X) : Prop :=
  let constantRow (a b : X) := ∀ t, K a t b
  let edge (a b : X) := ∃ v w, K a b v ∧ constantRow v w
  let row (a b : X) := ∀ t, edge a t ↔ edge b t
  let full (S : X → X → Prop) :=
    (∀ a, ∃ b, S a b) ∧ (∀ b, ∃ a, S a b)
  let action (S : X → X → Prop) :=
    full S ∧
    (∀ {a b c d}, row a c → row b d → S a b → S c d) ∧
    (∀ {a b c d}, S a c → S b d → ∀ t, K a b t ↔ K c d t)
  let quarter (R : X → X → Prop) :=
    action R ∧
    (∀ S, action S → ∀ {a b c d}, S a c → S b d → (R a b ↔ R c d)) ∧
    (∀ a b c d u, R a b → R b c → R c d → R d u → row u a) ∧
    (∃ a b c, R a b ∧ R b c ∧ ¬ row c a)
  let half (a b : X) := ∃ R, quarter R ∧ ∃ u, R a u ∧ R u b
  let along (a b : X) := half a a ∨ ∀ S, action S → S a a → S b b
  let motion (H : X → X → Prop) :=
    full H ∧ ∀ {a b}, H a b → ∀ i, along i a ↔ along i b
  let hit (a b : X) := ∃ v, half v v ∧ K a b v
  let coupled (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {a b c d}, H a c → J b d → hit a b → hit c d
  ∃ i v t, (∃ j, constantRow j i) ∧ half x v ∧ K v y t ∧
    ((half t t ∧ half z z) ∨ ∃ H J, coupled H J ∧ H i t ∧ H z i)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- A self-adjoint input cannot square to minus three. Only the first
    of the two readings has to be self-adjoint. -/
theorem hs_match_real (w : rw_marked Q e o f M D P)
    (xy : ap_value Q e o x y a) (sa : am_star Q e o a a)
    (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) : ap_value Q e o u v a := by
  have g := an_group w
  obtain ⟨t,two⟩ := g.reversible.toProbeSum.total e e
  obtain ⟨n,three⟩ := g.reversible.toProbeSum.total t e
  obtain ⟨b,uv,_⟩ := ap_total w u v
  rcases hs_match_ambiguity w two three xy uv h with eq|⟨ab,mul⟩
  · exact ap_compat w uv am_refl am_refl (am_rev eq)
  obtain ⟨p,aa,_⟩ := am_total w xy.1 a
  have pn := ag_distrib w ab aa mul (am_zero_right w xy.1)
  have pos := ro_rise w (ro_add w (ro_unit w).1 (ro_unit w).1 two) (ro_unit w) three
  exact (pos.2 (ro_proper w ⟨a,sa,aa⟩ pos.1 pn).2).elim

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
section
variable {A B C F G T U V W Z : X × X × X}

/-- Coordinate conjugation on the recovered scalar rows. -/
def hp_conjugate (Q : X → X → Prop) (e o : X) (A U : X × X × X) :=
  am_star Q e o A.1 U.1 ∧ am_star Q e o A.2.1 U.2.1 ∧ am_star Q e o A.2.2 U.2.2

/-- Evaluate H(A,B) and H(conj B,conj A) using the same three products. -/
theorem hp_conjugate_pair (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y)
    (uu : hp_coords Q e o f U u) (vv : hp_coords Q e o f V v)
    (au : hp_conjugate Q e o A U) (bv : hp_conjugate Q e o B V)
    (h : hs_pair Q e o sign A.1 x B.1 y r) : hs_pair Q e o sign V.1 v U.1 u r := by
  obtain ⟨i,a₀,_⟩ := am_total w xa.1.1 V.1
  obtain ⟨j,a₁,_⟩ := am_total w xa.1.2.1 V.2.1
  obtain ⟨k,a₂,_⟩ := am_total w xa.1.2.2 V.2.2
  obtain ⟨t,jk⟩ := (an_group w).reversible.toProbeSum.total j k
  obtain ⟨s,ts⟩ := hs_sign_total w sign t
  obtain ⟨p,is'⟩ := (an_group w).reversible.toProbeSum.total i s
  obtain ⟨_,af,ax⟩ := xa.2
  obtain ⟨_,bf,by'⟩ := yb.2
  obtain ⟨_,uf,uz⟩ := uu.2
  obtain ⟨_,vf,vz⟩ := vv.2
  have xy := ap_formula w ax af by' bf bv.2.1 bv.2.2 a₁ a₂ jk
  have eq := hs_unique w (show hs_pair Q e o sign A.1 x B.1 y p from
    ⟨V.1,i,t,s,bv.1,a₀,xy,ts,is'⟩) h
  have vu := ap_formula w vz vf uz uf (am_star_rev w au.2.1) (am_star_rev w au.2.2)
    (aq_comm w a₁ vv.1.2.1) (aq_comm w a₂ vv.1.2.2) jk
  exact ⟨A.1,i,t,s,am_star_rev w au.1,aq_comm w a₀ vv.1.1,vu,ts,
    (ag_rows w am_refl am_refl eq).mp is'⟩

end
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- A point has one scalar coordinate and one plane coordinate. -/
def hs_form (Q : X → X → Prop) (e o : X) (sign : Bool) (A B : X × X) (r : X) :=
  hs_pair Q e o sign A.1 A.2 B.1 B.2 r

def hs_mirror (Q : X → X → Prop) (e o f : X) (A U : X × X) :=
  ∃ i j k l, hp_coords Q e o f (A.1,i,j) A.2 ∧ hp_coords Q e o f (U.1,k,l) U.2 ∧
    hp_conjugate Q e o (A.1,i,j) (U.1,k,l)

/-- All arguments are reversed at the same output row. -/
def hs_reversal (Q : X → X → Prop) (e o : X) (sign : Bool)
    (R : (X × X) → (X × X) → Prop) :=
  ∀ {A B U V}, R A U → R B V → ∀ r, hs_form Q e o sign A B r ↔ hs_form Q e o sign V U r

theorem hs_mirror_total (w : rw_marked Q e o f M D P) (ra : Aligned Q e A.1) :
    ∃ U, hs_mirror Q e o f A U := by
  obtain ⟨i,j,xa⟩ := hp_resolve w ra A.2
  obtain ⟨b,rb,ab,_⟩ := am_star_total w ra
  obtain ⟨k,rk,ik,_⟩ := am_star_total w xa.1.2.1
  obtain ⟨l,rl,jl,_⟩ := am_star_total w xa.1.2.2
  have ht : hp_axes Q e (b,k,l) := ⟨rb,rk,rl⟩
  obtain ⟨u,tu⟩ := hp_coords_total w ht
  exact ⟨(b,u),i,j,k,l,xa,tu,ab,ik,jl⟩

theorem hs_mirror_back (w : rw_marked Q e o f M D P) (h : hs_mirror Q e o f A U) :
    hs_mirror Q e o f U A := by
  obtain ⟨i,j,k,l,xa,tu,c⟩ := h
  exact ⟨k,l,i,j,tu,xa,am_star_rev w c.1,am_star_rev w c.2.1,am_star_rev w c.2.2⟩

theorem hs_mirror_law (w : rw_marked Q e o f M D P) (sign : Bool) :
    hs_reversal Q e o sign (hs_mirror Q e o f) := by
  have one {A B U V : X × X} (h : hs_mirror Q e o f A U) (g : hs_mirror Q e o f B V)
      (r : X) (pair : hs_form Q e o sign A B r) : hs_form Q e o sign V U r := by
    obtain ⟨_,_,_,_,ax,ux,au⟩ := h
    obtain ⟨_,_,_,_,by',vy,bv⟩ := g
    exact hp_conjugate_pair w ax by' ux vy au bv pair
  intro A B U V h g r
  exact ⟨one h g r,one (hs_mirror_back w g) (hs_mirror_back w h) r⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

/-- Agreement of a signed functional on the three basis vectors suffices.
    Testing all scalar triples is convenient for the uniqueness statement. -/
theorem hp_separate (w : rw_marked Q e o f M D P)
    (tp : hp_coords Q e o f T p) (zs : hp_coords Q e o f Z s)
    (h : ∀ (A : X × X × X) x i j, hp_coords Q e o f A x →
      hs_pair Q e o sign A.1 x T.1 p i → hs_pair Q e o sign A.1 x Z.1 s j → SameRow Q i j) :
    hp_same Q T Z ∧ SameRow Q p s := by
  obtain ⟨C,tc,_⟩ := hp_correct_total w sign tp.1
  obtain ⟨W,zw,_⟩ := hp_correct_total w sign zs.1
  have ct := hp_correct_rev w tc
  have wz := hp_correct_rev w zw
  have test {A : X × X × X} {i j : X} (ha : hp_axes Q e A)
      (ai : hp_dot Q e o A C i) (aj : hp_dot Q e o A W j) : SameRow Q i j := by
    obtain ⟨x,xa⟩ := hp_coords_total w ha
    exact h A x i j xa (hp_evaluate w xa tp ct ai) (hp_evaluate w xa zs wz aj)
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have h₀ : hp_axes Q e (e,o,o) := ⟨am_unit,am_null w,am_null w⟩
  have h₁ : hp_axes Q e (o,e,o) := ⟨am_null w,am_unit,am_null w⟩
  have h₂ : hp_axes Q e (o,o,e) := ⟨am_null w,am_null w,am_unit⟩
  have d₀ (B : X × X × X) : hp_dot Q e o (e,o,o) B B.1 :=
    ⟨B.1,o,o,o,am_one_left,am_zero_left,am_zero_left,(zero o).1,(zero B.1).2⟩
  have d₁ (B : X × X × X) : hp_dot Q e o (o,e,o) B B.2.1 :=
    ⟨o,B.2.1,o,B.2.1,am_zero_left,am_one_left,am_zero_left,(zero B.2.1).2,(zero B.2.1).1⟩
  have d₂ (B : X × X × X) : hp_dot Q e o (o,o,e) B B.2.2 :=
    ⟨o,o,B.2.2,B.2.2,am_zero_left,am_zero_left,am_one_left,(zero B.2.2).1,(zero B.2.2).1⟩
  have eq₀ := test h₀ (d₀ C) (d₀ W)
  have eq₁ := test h₁ (d₁ C) (d₁ W)
  have eq₂ := test h₂ (d₂ C) (d₂ W)
  obtain ⟨_,_,a,b,c,d',e'⟩ := ct
  obtain ⟨_,_,i,j,k,l,m⟩ := wz
  have same₀ := am_star_congr w a i eq₀
  have same₁ := hs_sign_unique w d' l (am_star_congr w b j eq₁)
  have same₂ := hs_sign_unique w e' m (am_star_congr w c k eq₂)
  obtain ⟨_,tf,sum⟩ := tp.2
  obtain ⟨_,zf,add⟩ := zs.2
  exact ⟨⟨same₀,same₁,same₂⟩,g.single
    ((ag_rows w same₁ (am_congr w tf zf same₂ am_refl) am_refl).mp sum) add⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- The three real readings on x and its double force the corresponding
    images to be a point and its own double. No action on sums is assumed. -/
theorem hs_force_double (w : rw_marked Q e o f M D P)
    (xz : IntrinsicSum Q x x z) (hx : hs_match (ac_compact Q e o) (ac_partner Q e o) x x u u)
    (hz : hs_match (ac_compact Q e o) (ac_partner Q e o) z z p p) (hm : hs_match (ac_compact Q e o) (ac_partner Q e o) z x p u) :
    IntrinsicSum Q u u p := by
  have g := an_group w
  obtain ⟨a,xx,_⟩ := ap_total w x x
  obtain ⟨b,aa⟩ := g.reversible.toProbeSum.total a a
  obtain ⟨c,bb⟩ := g.reversible.toProbeSum.total b b
  have sa := ah_symmetric w xx xx
  have sb := ap_star_add w sa sa aa aa
  have sc := ap_star_add w sb sb bb bb
  have zx := ap_add w xx xx xz aa
  have zz := ah_add_right w zx zx xz bb
  have uu := hs_match_real w xx sa hx
  have pu := hs_match_real w zx sb hm
  have pp := hs_match_real w zz sc hz
  obtain ⟨t,ut⟩ := g.reversible.toProbeSum.total u u
  have tu := ap_add w uu uu ut aa
  have tt := ah_add_right w tu tu ut bb
  have pt := ah_add_right w pu pu ut bb
  have tp := ap_swap w pt sc
  exact (ag_rows w am_refl am_refl (hs_probe_identify w tt pt tp pp)).mp ut

/-- Five positions of the two tables suffice. The second copy of x
    is derived in the target solely from the three Gram positions. -/
theorem hs_five_cells (w : rw_marked Q e o f M D P)
    (xz : IntrinsicSum Q x x z) (hx : hs_match (ac_compact Q e o) (ac_partner Q e o) x x u u)
    (hz : hs_match (ac_compact Q e o) (ac_partner Q e o) z z p p) (hm : hs_match (ac_compact Q e o) (ac_partner Q e o) z x p u)
    (h : hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v) (k' : hs_match (ac_compact Q e o) (ac_partner Q e o) z y p v) :
    ap_value Q e o x y a ↔ ap_value Q e o u v a := by
  have up := hs_force_double w xz hx hz hm
  refine ⟨fun xy => hs_match_twice w xy xz up h k',?_⟩
  intro uv
  obtain ⟨_,xy,_⟩ := ap_total w x y
  exact ap_compat w xy am_refl am_refl (ap_unique w (hs_match_twice w xy xz up h k') uv)

/-- A relation defined at every input supplies the doubled probe.
    Testing both tables forces the complete plane pairing. -/
theorem hs_whole_pair (w : rw_marked Q e o f M D P) {R : X → X → Prop}
    (all : ∀ x, ∃ u, R x u)
    (matchings : ∀ {x y u v}, R x u → R y v → hs_match (ac_compact Q e o) (ac_partner Q e o) x y u v)
    (xu : R x u) (yv : R y v) : ap_value Q e o x y a ↔ ap_value Q e o u v a := by
  obtain ⟨z,xz⟩ := (an_group w).reversible.toProbeSum.total x x
  obtain ⟨p,zp⟩ := all z
  exact hs_five_cells w xz (matchings xu xu) (matchings zp zp) (matchings zp xu)
    (matchings xu yv) (matchings zp yv)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {a' b' c' d' k' u' v' : X}

theorem hs_args (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) : Aligned Q e a ∧ Aligned Q e b := by
  obtain ⟨_,_,_,_,bi,ai,_⟩ := h
  exact ⟨ad_axis w ai,am_star_axis w bi⟩

theorem hs_swap (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) (st : am_star Q e o r s) :
    hs_pair Q e o sign b y a x s := by
  obtain ⟨ra,rb⟩ := hs_args w h
  obtain ⟨_,rev⟩ := hs_total w sign rb ra y x
  have eq := am_star_congr w (hs_adjoint w h rev) st am_refl
  obtain ⟨i,u,v,t,ai,bi,yx,vt,sum⟩ := rev
  exact ⟨i,u,v,t,ai,bi,yx,vt,(ag_rows w am_refl am_refl eq).mp sum⟩

theorem hs_add (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x c z r) (g : hs_pair Q e o sign b y c z s)
    (ab : IntrinsicSum Q a b d) (xy : IntrinsicSum Q x y v) (rs : IntrinsicSum Q r s t) :
    hs_pair Q e o sign d v c z t := by
  obtain ⟨i,p,u,m,ci,ai,xz,um,pm⟩ := h
  obtain ⟨j,q,l,n,cj,bj,yz,ln,qn⟩ := g
  have bi := am_move w bj am_refl (am_star_congr w cj ci am_refl) am_refl
  have rd := an_sum_axis w (ad_axis w ai) (ad_axis w bi) ab
  obtain ⟨k,di,_⟩ := am_total w rd i
  obtain ⟨h',ul⟩ := (an_group w).reversible.toProbeSum.total u l
  obtain ⟨z',mn,rev⟩ := hp_sign_sum w um ln ul
  exact ⟨i,k,h',z',ci,di,ap_add w xz yz xy ul,hs_reverse_sign w rev,
    raq_medial w pm qn (ad_right w (an_group w) ab ai bi di) mn rs⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

theorem hp_dot_add (w : rw_marked Q e o f M D P)
    (h : hp_dot Q e o A B r) (g : hp_dot Q e o A C s)
    (bc : hp_add Q B C F) (rs : IntrinsicSum Q r s t) : hp_dot Q e o A F t := by
  obtain ⟨i,j,k,l,ai,bj,ck,jk,il⟩ := h
  obtain ⟨p,q,u,v,ap,bq,cu,qu,pv⟩ := g
  obtain ⟨a,ha,_⟩ := am_total w (ad_axis w ai) F.1
  obtain ⟨b,hb,_⟩ := am_total w (ad_axis w bj) F.2.1
  obtain ⟨c,hc,_⟩ := am_total w (ad_axis w ck) F.2.2
  obtain ⟨d,ld⟩ := (an_group w).reversible.toProbeSum.total l v
  exact ⟨a,b,c,d,ha,hb,hc,
    raq_medial w jk qu (ag_distrib w bc.2.1 bj bq hb) (ag_distrib w bc.2.2 ck cu hc) ld,
    raq_medial w il pv (ag_distrib w bc.1 ai ap ha) ld rs⟩

theorem hp_dot_annul (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (ab : hp_wedge Q e o A B C) : hp_dot Q e o A C o := by
  obtain ⟨_,i,j,k,t,ai,bj,ck,jk,_⟩ := hp_dot_total w ha C
  exact ⟨i,j,k,t,ai,bj,ck,jk,hp_first_dot w ab ai bj ck jk⟩

/-- Polarize the repeated column identity at A + F. This works even if
    the signed form has nonzero null vectors. -/
theorem hp_exchange (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hf : hp_axes Q e F)
    (ab : hp_wedge Q e o A B C) (fb : hp_wedge Q e o F B G)
    (ag : hp_dot Q e o A G s) (fc : hp_dot Q e o F C r) : IntrinsicSum Q r s o := by
  obtain ⟨U,af⟩ := hp_add_total w A F
  obtain ⟨V,cg⟩ := hp_add_total w C G
  have hu : hp_axes Q e U := ⟨an_sum_axis w ha.1 hf.1 af.1,
    an_sum_axis w ha.2.1 hf.2.1 af.2.1,an_sum_axis w ha.2.2 hf.2.2 af.2.2⟩
  have ub : hp_wedge Q e o U B V :=
    ⟨hp_minor_left w ab.1 fb.1 af.2.1 af.2.2 cg.1,
     hp_minor_left w ab.2.1 fb.2.1 af.2.2 af.1 cg.2.1,
     hp_minor_left w ab.2.2 fb.2.2 af.1 af.2.1 cg.2.2⟩
  have hv := hp_wedge_axes w hb ub
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨t,sr⟩ := g.reversible.toProbeSum.total s r
  have av := hp_dot_add w (hp_dot_annul w ha ab) ag cg (zero s).1
  have fv := hp_dot_add w fc (hp_dot_annul w hf fb) cg (zero r).2
  have vu := hp_dot_add w (hp_dot_swap w hv av) (hp_dot_swap w hv fv) af sr
  obtain ⟨_,_,_,_,ai,bj,ck,jk,it⟩ := hp_dot_swap w hu vu
  have eq := g.single it (hp_first_dot w ub ai bj ck jk)
  exact an_swap w ((ag_rows w am_refl am_refl eq).mp sr)

theorem hp_exchange_zero (w : rw_marked Q e o f M D P)
    (ha : hp_axes Q e A) (hb : hp_axes Q e B) (hf : hp_axes Q e F)
    (ab : hp_wedge Q e o A B C) (fb : hp_wedge Q e o F B G)
    (ag : hp_dot Q e o A G o) (fc : hp_dot Q e o F C r) : SameRow Q r o := by
  have g := an_group w
  exact g.single (g.reversible.toProbeSum.zero g.origin r).2 (hp_exchange w ha hb hf ab fb ag fc)

/-- The complement of the two polar inputs has zero wedge with the pole.
    Only three tests of the alternating volume are needed. -/
theorem hp_perpendicular_wedge (w : rw_marked Q e o f M D P)
    (ab : hp_polar Q e o f sign A x B y T p) (uz : hp_coords Q e o f U z)
    (ua : hs_pair Q e o sign U.1 z A.1 x o) (ub : hs_pair Q e o sign U.1 z B.1 y o)
    (tu : hp_wedge Q e o T U C) : hp_same Q C (o,o,o) := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have test {F : X × X × X} {r : X} (hf : hp_axes Q e F)
      (fc : hp_dot Q e o F C r) : SameRow Q r o := by
    obtain ⟨v,fv⟩ := hp_coords_total w hf
    obtain ⟨Z,s,fu⟩ := hp_polar_total w sign fv uz
    obtain ⟨i,fa⟩ := hs_total w sign hf.1 ab.1.1.1 v x
    obtain ⟨j,fb⟩ := hs_total w sign hf.1 ab.2.1.1.1 v y
    have det : hp_minor Q e o i j o o o :=
      ⟨o,o,am_zero_right w (hs_axis w fa),am_zero_right w (hs_axis w fb),(zero o).1⟩
    have hit := (hp_lagrange_minor w fu ab fa fb ua ub).mp det
    obtain ⟨G,fg,gz⟩ := fu.2.2.2
    exact hp_exchange_zero w ab.2.2.1.1 uz.1 hf tu fg
      (hp_read_dot w ab.2.2.1 fu.2.2.1 gz hit) fc
  have h₀ : hp_axes Q e (e,o,o) := ⟨am_unit,am_null w,am_null w⟩
  have h₁ : hp_axes Q e (o,e,o) := ⟨am_null w,am_unit,am_null w⟩
  have h₂ : hp_axes Q e (o,o,e) := ⟨am_null w,am_null w,am_unit⟩
  exact ⟨test h₀ (r := C.1)
      ⟨C.1,o,o,o,am_one_left,am_zero_left,am_zero_left,(zero o).1,(zero C.1).2⟩,
    test h₁ (r := C.2.1)
      ⟨o,C.2.1,o,C.2.1,am_zero_left,am_one_left,am_zero_left,(zero C.2.1).2,(zero C.2.1).1⟩,
    test h₂ (r := C.2.2)
      ⟨o,o,C.2.2,C.2.2,am_zero_left,am_zero_left,am_one_left,(zero C.2.2).1,(zero C.2.2).1⟩⟩

/-- If the pole is live, every vector in the common perpendicular is its
    scalar multiple, including a vector with zero signed norm. -/
theorem hp_complement (w : rw_marked Q e o f M D P)
    (ab : hp_polar Q e o f sign A x B y T p) (live : ¬ hp_same Q T (o,o,o))
    (uz : hp_coords Q e o f U z)
    (ua : hs_pair Q e o sign U.1 z A.1 x o) (ub : hs_pair Q e o sign U.1 z B.1 y o) :
    ∃ k, am_mul Q e o k T.1 U.1 ∧ am_mul Q e o k p z := by
  have tp := ab.2.2.1
  obtain ⟨C,tu⟩ := hp_total w tp.1 U
  have van := hp_perpendicular_wedge w ab uz ua ub tu
  obtain ⟨k,mul⟩ := ((hp_dependence w tp.1 uz.1 tu).mp van).resolve_left live
  obtain ⟨v,kv,_⟩ := am_total w (ad_axis w mul.1) p
  have uv := hp_coords_scale w (Z := U) tp mul kv
  obtain ⟨_,vf,sv⟩ := uv.2
  obtain ⟨_,zf,sz⟩ := uz.2
  have vz := (an_group w).single
    ((ag_rows w am_refl (am_congr w vf zf am_refl am_refl) am_refl).mp sv) sz
  exact ⟨k,mul.1,am_move w kv am_refl am_refl vz⟩

theorem hp_live_pole (w : rw_marked Q e o f M D P)
    (ab : hp_polar Q e o f sign A x B y T p)
    (na : ¬ hs_pair Q e o sign A.1 x A.1 x o) (nb : ¬ hs_pair Q e o sign B.1 y B.1 y o)
    (orth : hs_pair Q e o sign A.1 x B.1 y o) : ¬ hp_same Q T (o,o,o) := by
  obtain ⟨i,aa⟩ := hs_total w sign ab.1.1.1 ab.1.1.1 x x
  obtain ⟨j,bb⟩ := hs_total w sign ab.2.1.1.1 ab.2.1.1.1 y y
  obtain ⟨k,ij,_⟩ := am_total w (hs_axis w aa) j
  have nk := aq_live w ij (fun h => na ((hs_zero w aa).mp h)) (fun h => nb ((hs_zero w bb).mp h))
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have tt := (hp_lagrange_minor w ab ab aa orth (hs_swap w orth am_star_zero) bb).mp
    (show hp_minor Q e o i o o j k from ⟨k,o,ij,am_zero_left,(zero k).1⟩)
  intro h
  obtain ⟨ao,xo⟩ := (hs_anisotropic w).mp ((hp_compact_null w ab.2.2.1).mpr h)
  have z : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  exact nk ((hs_zero w tt).mpr ⟨o,o,o,o,.inl ⟨ao,am_refl⟩,.inl ⟨ao,am_refl⟩,
    ap_compat w (ap_zero w p) (am_rev xo) am_refl am_refl,z,(zero o).1⟩)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}
variable {I : Type} {Y Z' : I → X × X}

theorem hs_reversed_read (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (au : R A U) (bv : R B V) :
    hs_read Q e o sign A.1 A.2 B.1 B.2 q t ↔ hs_read Q e o sign U.1 U.2 V.1 V.2 q t := by
  constructor
  · rintro ⟨i,j,c,d,r,s,aa,bb,ab,ba,ij,cd,n,div,sum⟩
    exact ⟨i,j,d,c,r,s,(law au au i).mp aa,(law bv bv j).mp bb,
      (law bv au d).mp ba,(law au bv c).mp ab,ij,aq_comm w cd (hs_axis w ba),n,div,sum⟩
  rintro ⟨i,j,c,d,r,s,uu,vv,uv,vu,ij,cd,n,div,sum⟩
  exact ⟨i,j,d,c,r,s,(law au au i).mpr uu,(law bv bv j).mpr vv,
    (law au bv d).mpr vu,(law bv au c).mpr uv,ij,aq_comm w cd (hs_axis w vu),n,div,sum⟩

/-- In the row language subtraction is specified by b+d=a, y+v=x.
    Move the same difference through each slot of the signed pairing. -/
theorem hs_minus_left (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x c z i) (g : hs_pair Q e o sign b y c z j)
    (bd : IntrinsicSum Q b d a) (yv : IntrinsicSum Q y v x)
    (jk : IntrinsicSum Q j k i) : hs_pair Q e o sign d v c z k := by
  have rd := az_diff_axis w (hs_args w g).1 (hs_args w h).1 bd
  obtain ⟨l,dl⟩ := hs_total w sign rd (hs_args w h).2 v z
  obtain ⟨_,jl⟩ := (an_group w).reversible.toProbeSum.total j l
  have eq := hs_unique w (hs_add w g dl bd yv jl) h
  have lk := (an_group w).cancel jl jk eq
  obtain ⟨a',b',c',d',s',m',p',t',sum⟩ := dl
  exact ⟨a',b',c',d',s',m',p',t',(ag_rows w am_refl am_refl lk).mp sum⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}
variable {H J N H' J' N' : X → Prop}

/-- Joint rescaling of a homogeneous scalar coordinate and its plane row. -/
def hs_smul (Q : X → X → Prop) (e o l : X) (A U : X × X) :=
  am_mul Q e o l A.1 U.1 ∧ am_mul Q e o l A.2 U.2

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- Two self-adjoint bases with the same cube agree. If they were
    different then their product would be the square of their sum.
    Expanding that square leaves three nonnegative terms adding to zero. -/
theorem hs_real_cube (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a a) (sb : am_star Q e o b b)
    (h : hs_cube Q e o a r) (g : hs_cube Q e o b r) : SameRow Q a b := by
  rcases hs_row_cases w a b with eq|ne
  · exact eq
  have group := an_group w
  have ra := am_star_axis w sa
  have rb := am_star_axis w sb
  obtain ⟨k,rk,sum,_⟩ := ah_sum w ra rb
  obtain ⟨p,ab,_⟩ := am_total w ra b
  have kk := hs_equal_cubes w h g ne am_refl sum ab
  have sq : ro_real_square Q e o p := ⟨k,ap_star_add w sa sb sum sum,kk⟩
  obtain ⟨u,aa,_⟩ := am_total w ra a
  obtain ⟨v,bb,_⟩ := am_total w rb b
  obtain ⟨i,ak,_⟩ := am_total w ra k
  obtain ⟨j,bk,_⟩ := am_total w rb k
  have pu := an_swap w (ag_distrib w sum aa ab ak)
  have pv := ag_distrib w sum (aq_comm w ab rb) bb bk
  have ij := ad_right w group sum ak bk kk
  obtain ⟨t,uj⟩ := group.reversible.toProbeSum.total u j
  have zero := group.cancel (az_rotate w pu uj ij) (group.reversible.toProbeSum.zero group.origin p).2 am_refl
  have vb : ro_real_square Q e o v := ⟨b,sb,bb⟩
  obtain ⟨uo,jo⟩ := ro_proper w ⟨a,sa,aa⟩ (ro_add w sq vb pv) ((ag_rows w am_refl am_refl zero).mp uj)
  have vo := (ro_proper w sq vb ((ag_rows w am_refl am_refl jo).mp pv)).2
  exact am_trans (((am_zero w aa).mp uo).elim id id)
    (am_rev (((am_zero w bb).mp vo).elim id id))

theorem hs_fixed_shift (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a a) (sb : am_star Q e o b b)
    (h : ac_shift Q e o a r) (g : ac_shift Q e o b r) : SameRow Q a b := by
  obtain ⟨u,i,eu,uu,ui⟩ := h
  obtain ⟨v,j,ev,vv,vj⟩ := g
  exact (an_group w).cancel eu ev (hs_real_cube w (ap_star_add w am_star_one sa eu eu)
    (ap_star_add w am_star_one sb ev ev) ⟨i,uu,ui⟩ ⟨j,vv,vj⟩)

/-- Cubing commutes with multiplication, at the internally constructed
    exponent obtained by two successor steps from the unit. -/
theorem hs_cube_product (w : rw_marked Q e o f M D P)
    (h : hs_cube Q e o a r) (g : hs_cube Q e o b s)
    (ab : am_mul Q e o a b c) (rs : am_mul Q e o r s t) : hs_cube Q e o c t := by
  obtain ⟨_,aa,ar⟩ := h
  obtain ⟨_,bb,bs⟩ := g
  obtain ⟨d,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨_,de⟩ := (an_group w).reversible.toProbeSum.total d e
  have rc := am_closed w ab (ad_axis w bb)
  obtain ⟨i,cc,_⟩ := am_total w rc c
  have pa := rpow_succ (rpow_succ (rpow_one w (ad_axis w aa)) ee aa) de ar
  have pb := rpow_succ (rpow_succ (rpow_one w (ad_axis w bb)) ee bb) de bs
  have pc := (rpow_product w ab pa pb).mpr rs
  exact ⟨i,cc,(rpow_step w (rpow_succ (rpow_one w rc) ee cc) de).mp pc⟩

/-- A scalar sharing its cube with a self-adjoint scalar has the same
    squared norm. This does not assert equality of the scalars. -/
theorem hs_cube_modulus (w : rw_marked Q e o f M D P)
    (sa : am_star Q e o a a) (uv : am_star Q e o u v)
    (g : hs_cube Q e o a r) (h : hs_cube Q e o u r)
    (aa : am_mul Q e o a a k) : am_mul Q e o u v k := by
  obtain ⟨i,m,s⟩ := g
  have sr := ac_star_product w sa (ac_star_product w sa sa m m) s s
  obtain ⟨_,uu,ur⟩ := h
  have rv := am_star_axis w (am_star_rev w uv)
  obtain ⟨j,vv,_⟩ := am_total w rv v
  obtain ⟨_,vt,_⟩ := am_total w rv j
  have st := ac_star_product w uv (ac_star_product w uv uv uu vv) ur vt
  have vr := am_move w vt am_refl am_refl (am_star_congr w st sr am_refl)
  obtain ⟨_,rr,_⟩ := am_total w (am_star_axis w sr) r
  obtain ⟨_,prod,_⟩ := am_total w (am_star_axis w uv) v
  have eq := hs_real_cube w (ro_self w (rr_norm w uv prod)) (ac_star_product w sa sa aa aa)
    (hs_cube_product w ⟨_,uu,ur⟩ ⟨j,vv,vr⟩ prod rr)
    (hs_cube_product w ⟨i,m,s⟩ ⟨i,m,s⟩ aa rr)
  exact am_move w prod am_refl am_refl eq

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

/-- Changing names for zero and the unit is legitimate even in the
    clauses asking for an exact endpoint. Use saturation of the motion. -/
theorem hs_rebase_mul (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j) (yz : SameRow Q y z)
    (h : am_mul Q a b k x y) : am_mul Q i j k x z := by
  rcases h with ⟨kb,yb⟩|⟨A,B,p,ak,xy⟩
  · exact .inl ⟨am_trans kb bj,am_trans (am_rev yz) (am_trans yb bj)⟩
  obtain ⟨V,s,m⟩ := am_full (am_exact w p)
  exact .inr ⟨V,B,pmv_of s,m _ _ _ _ ak ai am_refl,m _ _ _ _ xy am_refl yz⟩

theorem hs_rebase_recip (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_recip Q a b x y) : ac_recip Q i j x y := by
  rcases h with ⟨xb,yb⟩|xy
  · exact .inl ⟨am_trans xb bj,am_trans yb bj⟩
  exact .inr (hs_rebase_mul w ai bj ai xy)

theorem hs_rebase_value (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ap_value Q a b x y z) : ap_value Q i j x y z :=
  ⟨(ir_aligned (dc_rows w.1) ai am_refl).mp h.1,
    fun m => h.2 (hs_rebase_mul w (am_rev ai) (am_rev bj) am_refl m)⟩

theorem hs_rebase_shift (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_shift Q a b x z) : ac_shift Q i j x z := by
  obtain ⟨u,v,s,p,q⟩ := h
  exact ⟨u,v,(ag_rows w ai am_refl am_refl).mp s,
    hs_rebase_mul w ai bj am_refl p,hs_rebase_mul w ai bj am_refl q⟩

theorem hs_rebase_compact (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_compact Q a b x y z) : ac_compact Q i j x y z := by
  obtain ⟨c,v,s⟩ := h
  exact ⟨c,hs_rebase_value w ai bj v,hs_rebase_shift w ai bj s⟩

theorem hs_rebase_partner (w : rw_marked Q e o f M D P)
    (ai : SameRow Q a i) (bj : SameRow Q b j)
    (h : ac_partner Q a b x y z) : ac_partner Q i j x y z := by
  obtain ⟨c,d,t,v,s,g,r⟩ := h
  exact ⟨c,d,t,hs_rebase_value w ai bj v,(ag_rows w am_refl am_refl bj).mp s,
    hs_rebase_shift w ai bj g,hs_rebase_recip w ai bj r⟩

/-- A change of representative preserves the actual return test. -/
theorem hs_rebase_solution (sol : rax_solution Q e K L) (ei : SameRow Q e i) :
    rax_solution Q i K L := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have w' := rw_across (dc_rows w.1) ei am_refl am_refl w
  exact rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,_,_,_,w',
    fun x y z => (k x y z).trans ⟨hs_rebase_compact w ei am_refl,
      hs_rebase_compact w (am_rev ei) am_refl⟩,
    fun x y z => (l x y z).trans ⟨hs_rebase_partner w ei am_refl,
      hs_rebase_partner w (am_rev ei) am_refl⟩⟩)

/-- A constant row on the reciprocal face singles out exactly the
    same class of unit names as a constant row on the compact face. -/
theorem hs_partner_unit (w : rw_marked Q e o f M D P)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    hs_unit L i ↔ SameRow Q e i := by
  constructor
  · rintro ⟨u,h⟩
    exact ac_partner_unique w (ac_unit w (ap_null w (ra_origin w) u)).2 ((second u o i).mp (h o))
  intro ei
  refine ⟨o,?_⟩
  intro x
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact (second o x i).mpr ⟨o,o,e,ap_zero w x,(zero o).1,
    ⟨e,e,(zero e).2,am_one_left,am_one_left⟩,
    .inr (am_move w (am_one_right w am_unit) am_refl ei am_refl)⟩

theorem hs_common_unit (sol : rax_solution Q e K L) :
    (hs_unit K i ↔ SameRow Q e i) ∧ (hs_unit L i ↔ SameRow Q e i) := by
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact ⟨hs_unit_iff w k,hs_partner_unit w l⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

/-- Recover the two incidence predicates as the two zero-output tests. -/
theorem hs_links_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (∀ x y, Links K x y ↔ K x y o) ∧ (∀ x y, Links L x y ↔ L x y o) := by
  have k := au_links first
  have l := au_links second
  rcases rt_decide w with loop|off
  · obtain ⟨a,b⟩ := (ac_links w).1 loop
    obtain ⟨c,d⟩ := (ac_vanish w).1 loop
    exact ⟨fun x y => (k x y).trans ((b x y).symm.trans ((d x y).symm.trans (first x y o).symm)),
      fun x y => (l x y).trans ((a x y).symm.trans ((c x y).symm.trans (second x y o).symm))⟩
  obtain ⟨a,b⟩ := (ac_links w).2 off
  obtain ⟨c,d⟩ := (ac_vanish w).2 off
  exact ⟨fun x y => (k x y).trans ((a x y).symm.trans ((c x y).symm.trans (first x y o).symm)),
    fun x y => (l x y).trans ((b x y).symm.trans ((d x y).symm.trans (second x y o).symm))⟩

theorem hs_blank (w : rw_marked Q e o f M D P)
    (d : Equivalent Q R ∨ Equivalent (po_flip Q o) R) (blank : Origin R j) : SameRow Q j o := by
  apply (am_is_zero w).mp
  rcases d with h|h
  · exact (h.origin _).mpr blank
  exact (mi_origin (an_map w).1).mp ((h.origin _).mpr blank)

/-- The index and output of one constant row recover zero and one
    together. Every representative of either row works on both faces. -/
theorem hs_constant_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    (ConstantRow K j i ↔ SameRow Q j o ∧ SameRow Q e i) ∧
    (ConstantRow L j i ↔ SameRow Q j o ∧ SameRow Q e i) := by
  obtain ⟨k,l⟩ := hs_links_cells w first second
  have sides := au_pair w first second
  have dk : Equivalent Q (Links K) ∨ Equivalent (po_flip Q o) (Links K) :=
    sides.elim (fun t => .inl t.1) (fun t => .inr t.2)
  have dl : Equivalent Q (Links L) ∨ Equivalent (po_flip Q o) (Links L) :=
    sides.elim (fun t => .inr t.2) (fun t => .inl t.1)
  have val (jo : SameRow Q j o) (x : X) : ap_value Q e o j x o :=
    ap_compat w (ap_zero w x) (am_rev jo) am_refl am_refl
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro h
    have ei := (hs_unit_iff w first).mp ⟨j,h⟩
    refine ⟨hs_blank w dk ?_,ei⟩
    intro x jx
    have io := ac_compact_unique w ((first j x i).mp (h x))
      ((first j x o).mp ((k j x).mp jx))
    exact am_one_live w (am_trans ei io)
  · rintro ⟨jo,ei⟩ x
    obtain ⟨a,p,s⟩ := (ac_unit w (val jo x)).1
    exact (first _ _ _).mpr ⟨a,p,hs_shift_move w s am_refl ei⟩
  · intro h
    have ei := (hs_partner_unit w second).mp ⟨j,h⟩
    refine ⟨hs_blank w dl ?_,ei⟩
    intro x jx
    have io := ac_partner_unique w ((second j x i).mp (h x))
      ((second j x o).mp ((l j x).mp jx))
    exact am_one_live w (am_trans ei io)
  rintro ⟨jo,ei⟩ x
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  exact (second j x i).mpr ⟨o,o,e,val jo x,(zero o).1,
    ⟨e,e,(zero e).2,am_one_left,am_one_left⟩,
    .inr (am_move w (am_one_right w am_unit) am_refl ei am_refl)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

/-- One operation on a single table. Read its incidence, find a
    constant output and an origin, reverse the first point, and take
    the reciprocal extended by zero. No polarity tag is required. -/
def hs_mate (K : X → X → X → Prop) (x y z : X) :=
  ∃ i j v t, ConstantRow K j i ∧ IntrinsicSum (Links K) x v j ∧
    K v y t ∧ ac_recip (Links K) i j t z

theorem hs_mate_cell (w : rw_marked (Links K) e o f M D P)
    (marks : ∀ j i, ConstantRow K j i ↔ SameRow (Links K) j o ∧ SameRow (Links K) e i) :
    hs_mate K x y z ↔ ∃ v t, IntrinsicSum (Links K) x v o ∧ K v y t ∧
      ac_recip (Links K) e o t z := by
  constructor
  · rintro ⟨i,j,v,t,c,xv,vy,tz⟩
    obtain ⟨jo,ei⟩ := (marks j i).mp c
    exact ⟨v,t,(ag_rows w am_refl am_refl jo).mp xv,vy,
      hs_rebase_recip w (am_rev ei) jo tz⟩
  rintro ⟨v,t,xv,vy,tz⟩
  exact ⟨e,o,v,t,(marks o e).mpr ⟨am_refl,am_refl⟩,xv,vy,tz⟩

/-- At opposite first arguments the cubed output and the reciprocal
    output are reciprocal rows, including when both vanish. -/
theorem hs_opposite_cells (w : rw_marked Q e o f M D P)
    (xv : IntrinsicSum Q x v o) :
    ac_partner Q e o x y z ↔ ∃ t, ac_compact Q e o v y t ∧ ac_recip Q e o t z := by
  constructor
  · rintro ⟨a,b,t,xy,ab,s,r⟩
    exact ⟨t,⟨b,hs_negate_pair w xv ab xy,s⟩,r⟩
  rintro ⟨t,⟨b,vy,s⟩,r⟩
  obtain ⟨a,ba,_⟩ := (an_group w).inverse b
  exact ⟨a,b,t,hs_negate_pair w (an_swap w xv) ba vy,an_swap w ba,s,r⟩

theorem hs_opposite_back (w : rw_marked Q e o f M D P)
    (xv : IntrinsicSum Q x v o) :
    ac_compact Q e o x y z ↔ ∃ t, ac_partner Q e o v y t ∧ ac_recip Q e o t z := by
  constructor
  · intro h
    obtain ⟨a,p,s⟩ := h
    obtain ⟨_,r,axis⟩ := ac_shift_total w p.1
    have rz := am_along axis (ac_shift_unique w r s am_refl)
    obtain ⟨t,zt⟩ := ac_recip_total w rz
    exact ⟨t,(hs_opposite_cells w (an_swap w xv)).mpr ⟨z,⟨a,p,s⟩,zt⟩,hs_inverse_flip w zt⟩
  rintro ⟨t,h,tz⟩
  obtain ⟨c,⟨a,p,s⟩,ct⟩ := (hs_opposite_cells w (an_swap w xv)).mp h
  have cz := ac_recip_unique w (hs_inverse_flip w ct) tz am_refl
  exact ⟨a,p,hs_shift_move w s am_refl cz⟩

theorem hs_compact_mate (w : rw_marked (Links K) e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact (Links K) e o x y z) :
    hs_mate K x y z ↔ ac_partner (Links K) e o x y z := by
  refine (hs_mate_cell w (fun _ _ =>
    (hs_constant_cells w first (L := ac_partner (Links K) e o) (fun _ _ _ => Iff.rfl)).1)).trans ?_
  constructor
  · rintro ⟨v,t,xv,h,r⟩
    exact (hs_opposite_cells w xv).mpr ⟨t,(first _ _ _).mp h,r⟩
  intro h
  obtain ⟨v,xv,_⟩ := (an_group w).inverse x
  obtain ⟨t,k,r⟩ := (hs_opposite_cells w xv).mp h
  exact ⟨v,t,xv,(first _ _ _).mpr k,r⟩

theorem hs_partner_mate (w : rw_marked (Links L) e o f M D P)
    (second : ∀ x y z, L x y z ↔ ac_partner (Links L) e o x y z) :
    hs_mate L x y z ↔ ac_compact (Links L) e o x y z := by
  refine (hs_mate_cell w (fun _ _ =>
    (hs_constant_cells w (K := ac_compact (Links L) e o) (fun _ _ _ => Iff.rfl) second).2)).trans ?_
  constructor
  · rintro ⟨v,t,xv,h,r⟩
    exact (hs_opposite_back w xv).mpr ⟨t,(second _ _ _).mp h,r⟩
  intro h
  obtain ⟨v,xv,_⟩ := (an_group w).inverse x
  obtain ⟨t,l,r⟩ := (hs_opposite_back w xv).mp h
  exact ⟨v,t,xv,(second _ _ _).mpr l,r⟩

theorem hs_mates (sol : rax_solution Q e K L) :
    (∀ x y z, hs_mate K x y z ↔ L x y z) ∧ (∀ x y z, hs_mate L x y z ↔ K x y z) := by
  obtain ⟨h,g⟩ := hs_both_inputs sol
  constructor
  · obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp h)
    exact fun x y z => (hs_compact_mate w k).trans (l x y z).symm
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp g)
  exact fun x y z => (hs_partner_mate w l).trans (k x y z).symm

theorem hs_replace_tables {U V : X → X → X → Prop} (sol : rax_solution Q e K L)
    (k : ∀ x y z, U x y z ↔ K x y z) (l : ∀ x y z, V x y z ↔ L x y z) :
    rax_solution Q e U V := by
  obtain ⟨o,f,M,D,P,w,h,g⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  exact rax_solution_iff.mpr (au_criterion.mpr ⟨o,f,M,D,P,w,
    fun x y z => (k x y z).trans (h x y z),fun x y z => (l x y z).trans (g x y z)⟩)

theorem hs_mate_return (sol : rax_solution Q e K L) :
    rax_solution (Links K) e K (hs_mate K) ∧ rax_solution (Links L) e (hs_mate L) L := by
  obtain ⟨a,b⟩ := hs_both_inputs sol
  obtain ⟨h,g⟩ := hs_mates sol
  exact ⟨hs_replace_tables a (fun _ _ _ => Iff.rfl) h,hs_replace_tables b g (fun _ _ _ => Iff.rfl)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}

theorem hs_face_order (sol : rax_solution Q e K L) : ¬ Links K e e ∧ Links L e e := by
  obtain ⟨o,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨a,b⟩ := hs_links_cells w k l
  obtain ⟨z,n⟩ := ac_marks w
  exact ⟨fun h => n ((k e e o).mp ((a e e).mp h)),(b e e).mpr ((l e e o).mpr z)⟩

/-- One ternary table is the only free datum. The candidate mark is
    bound here. Both placements of the table use the literal observation
    rule, and the other table is computed in each placement. -/
def hs_face (K : X → X → X → Prop) :=
  ∃ i, rw_at (Links K) i ∧
    (Concise.ContactInput.observe (Links K) i K (hs_mate K) ∨
     Concise.ContactInput.observe (Links K) i (hs_mate K) K)

theorem hs_literal_solution :
    rax_solution Q e K L ↔ rw_at Q e ∧ Concise.ContactInput.observe Q e K L := by
  refine rax_recover.trans ?_
  constructor
  · rintro ⟨⟨o,f,M,D,P,w⟩,h⟩
    exact ⟨⟨o,f,M,D,P,w⟩,(rax_literal w).mpr h⟩
  rintro ⟨⟨o,f,M,D,P,w⟩,h⟩
  exact ⟨⟨o,f,M,D,P,w⟩,(rax_literal w).mp h⟩

theorem hs_face_runs :
    hs_face K ↔ ∃ i, rax_solution (Links K) i K (hs_mate K) ∨
                      rax_solution (Links K) i (hs_mate K) K := by
  constructor
  · rintro ⟨i,w,h|h⟩
    · exact ⟨i,.inl (hs_literal_solution.mpr ⟨w,h⟩)⟩
    exact ⟨i,.inr (hs_literal_solution.mpr ⟨w,h⟩)⟩
  rintro ⟨i,h|h⟩
  · obtain ⟨w,k⟩ := hs_literal_solution.mp h
    exact ⟨i,w,.inl k⟩
  obtain ⟨w,k⟩ := hs_literal_solution.mp h
  exact ⟨i,w,.inr k⟩

theorem hs_face_of (sol : rax_solution Q e K L) : hs_face K ∧ hs_face L := by
  obtain ⟨h,g⟩ := hs_mate_return sol
  exact ⟨hs_face_runs.mpr ⟨e,.inl h⟩,hs_face_runs.mpr ⟨e,.inr g⟩⟩

theorem hs_face_unit (h : hs_face K) : ∃ i, hs_unit K i := by
  obtain ⟨i,s|s⟩ := hs_face_runs.mp h
  · exact ⟨i,(hs_common_unit s).1.mpr am_refl⟩
  exact ⟨i,(hs_common_unit s).2.mpr am_refl⟩

/-- The diagonal incidence at any recovered unit decides the order
    constructively. This works in the presence of repeated names. -/
theorem hs_face_at (h : hs_face K) (u : hs_unit K i) :
    (¬ Links K i i ∧ rax_solution (Links K) i K (hs_mate K)) ∨
    (Links K i i ∧ rax_solution (Links K) i (hs_mate K) K) := by
  obtain ⟨_,s|s⟩ := hs_face_runs.mp h
  · have r := hs_rebase_solution s ((hs_common_unit s).1.mp u)
    exact .inl ⟨(hs_face_order r).1,r⟩
  have r := hs_rebase_solution s ((hs_common_unit s).2.mp u)
  exact .inr ⟨(hs_face_order r).2,r⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

theorem hs_compact (w : rw_marked Q e o f M D P) :
    ac_compact Q e o x y z ↔ ∃ r, hs_pair Q e o true e x e y r ∧ hs_cube Q e o r z := by
  constructor
  · rintro ⟨a,xy,r,t,ea,sq,p⟩
    exact ⟨r,(hs_affine w).mpr ⟨a,a,xy,am_refl,ea⟩,t,sq,p⟩
  rintro ⟨r,h,t,sq,p⟩
  obtain ⟨a,b,xy,ab,eb⟩ := (hs_affine w).mp h
  exact ⟨a,xy,r,t,(ag_rows w am_refl (am_rev ab) am_refl).mp eb,sq,p⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {a' b' x' y' : X}

theorem hs_first (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r)
    (la : am_mul Q e o l a a') (lx : am_mul Q e o l x x') (lr : am_mul Q e o l r u) :
    hs_pair Q e o sign a' x' b y u := by
  obtain ⟨i,j,k,t,bi,ai,xy,kt,sum⟩ := h
  have rl := ad_axis w la
  obtain ⟨j',lj,_⟩ := am_total w rl j
  obtain ⟨k',lk,_⟩ := am_total w rl k
  obtain ⟨t',lt,_⟩ := am_total w rl t
  exact ⟨i,j',k',t',bi,am_compose w la ai lj,ap_linear w xy lx lk,
    hs_sign_scale w kt lk lt,ag_distrib w sum lj lt lr⟩

theorem hs_second (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r) (lm : am_star Q e o l m)
    (lb : am_mul Q e o l b b') (ly : am_mul Q e o l y y') (mr : am_mul Q e o m r u) :
    hs_pair Q e o sign a x b' y' u := by
  obtain ⟨i,j,k,t,bi,ai,xy,kt,sum⟩ := h
  have rm := ad_axis w mr
  obtain ⟨i',mi,_⟩ := am_total w rm i
  obtain ⟨j',mj,_⟩ := am_total w rm j
  obtain ⟨k',mk,_⟩ := am_total w rm k
  obtain ⟨t',mt,_⟩ := am_total w rm t
  obtain ⟨v,av,_⟩ := am_total w (ad_axis w ai) i'
  have jv := az_actions w (ap_star_add w) ai mj mi av
  exact ⟨i',j',k',t',ac_star_product w lm bi lb mi,
    am_move w av am_refl am_refl (am_rev jv),aq_second w xy lm ly mk,
    hs_sign_scale w kt mk mt,ag_distrib w sum mj mt mr⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- For a relation on homogeneous points, each legal output has a preimage
    among the legal inputs. The coordinate mirror below supplies these. -/
def hs_onto (Q : X → X → Prop) (e : X) (R : (X × X) → (X × X) → Prop) :=
  ∀ U : X × X, Aligned Q e U.1 → ∃ A : X × X, Aligned Q e A.1 ∧ R A U

theorem hs_mirror_onto (w : rw_marked Q e o f M D P) :
    hs_onto Q e (hs_mirror Q e o f) := by
  intro U ru
  obtain ⟨A,h⟩ := hs_mirror_total w (A := U) ru
  have g := hs_mirror_back w h
  obtain ⟨_,_,_,_,_,ha,_⟩ := h
  exact ⟨A,ha.1.1,g⟩

theorem hs_image_axis (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (au : R A U) (ra : Aligned Q e A.1) : Aligned Q e U.1 := by
  obtain ⟨r,h⟩ := hs_total w sign ra ra A.2 A.2
  exact (hs_args w ((law au au r).mp h)).1

theorem hs_compare (w : rw_marked Q e o f M D P) (sign : Bool)
    (ru : Aligned Q e U.1) (rv : Aligned Q e V.1)
    (test : ∀ B : X × X, Aligned Q e B.1 → ∃ i,
      hs_form Q e o sign B U i ∧ hs_form Q e o sign B V i) :
    SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2 := by
  obtain ⟨_,_,tp⟩ := hp_resolve w ru U.2
  obtain ⟨_,_,zs⟩ := hp_resolve w rv V.2
  have eq := hp_separate w (sign := sign) tp zs (by
    intro T x i j h tu tv
    obtain ⟨_,bu,bv⟩ := test (T.1,x) h.1.1
    exact am_trans (hs_unique w tu bu) (hs_unique w bv tv))
  exact ⟨eq.1.1,eq.2⟩

theorem hs_add_right (w : rw_marked Q e o f M D P)
    (h : hs_form Q e o sign T U i) (g : hs_form Q e o sign T V j)
    (uv : IntrinsicSum Q U.1 V.1 W.1) (xy : IntrinsicSum Q U.2 V.2 W.2)
    (ij : IntrinsicSum Q i j k) : hs_form Q e o sign T W k := by
  obtain ⟨a,_,ia,_⟩ := am_star_total w (hs_axis w h)
  obtain ⟨b,_,jb,_⟩ := am_star_total w (hs_axis w g)
  obtain ⟨_,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  exact hs_swap w (hs_add w (hs_swap w h ia) (hs_swap w g jb) uv xy ab)
    (am_star_rev w (ap_star_add w ia jb ij ab))

/-- Reversal and coverage already force additivity. No additive action
    is specified for R. All coordinates of the image are tested. -/
theorem hs_force_sum (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (onto : hs_onto Q e R)
    (ra : Aligned Q e A.1) (rb : Aligned Q e B.1)
    (au : R A U) (bv : R B V) (cw : R C W)
    (ab : IntrinsicSum Q A.1 B.1 C.1) (xy : IntrinsicSum Q A.2 B.2 C.2) :
    IntrinsicSum Q U.1 V.1 W.1 ∧ IntrinsicSum Q U.2 V.2 W.2 := by
  have ru := hs_image_axis w law au ra
  have rv := hs_image_axis w law bv rb
  have rc := hs_image_axis w law cw (an_sum_axis w ra rb ab)
  obtain ⟨i,uv⟩ := (an_group w).reversible.toProbeSum.total U.1 V.1
  obtain ⟨j,pq⟩ := (an_group w).reversible.toProbeSum.total U.2 V.2
  have eq := hs_compare w sign (U := (i,j)) (V := W) (an_sum_axis w ru rv uv) rc (by
    intro T rt
    obtain ⟨F,rf,ft⟩ := onto T rt
    obtain ⟨a,af⟩ := hs_total w sign ra rf A.2 F.2
    obtain ⟨b,bf⟩ := hs_total w sign rb rf B.2 F.2
    obtain ⟨c,sum⟩ := (an_group w).reversible.toProbeSum.total a b
    exact ⟨c,hs_add_right w (W := (i,j)) ((law au ft a).mp af) ((law bv ft b).mp bf) uv pq sum,
      (law cw ft c).mp (hs_add w af bf ab xy sum)⟩)
  exact ⟨(ag_rows w am_refl am_refl eq.1).mp uv,(ag_rows w am_refl am_refl eq.2).mp pq⟩

theorem hs_force_scale (w : rw_marked Q e o f M D P)
    (law : hs_reversal Q e o sign R) (onto : hs_onto Q e R) (ra : Aligned Q e A.1)
    (au : R A U) (bv : R B V) (lm : am_star Q e o l m) (la : hs_smul Q e o l A B) :
    hs_smul Q e o m U V := by
  have ru := hs_image_axis w law au ra
  have rv := hs_image_axis w law bv (am_closed w la.1 ra)
  have rm := am_star_axis w (am_star_rev w lm)
  obtain ⟨i,mi,_⟩ := am_total w rm U.1
  obtain ⟨j,mj,_⟩ := am_total w rm U.2
  have eq := hs_compare w sign (U := (i,j)) (V := V) (am_closed w mi ru) rv (by
    intro T rt
    obtain ⟨F,rf,ft⟩ := onto T rt
    obtain ⟨a,af⟩ := hs_total w sign ra rf A.2 F.2
    obtain ⟨b,lb,_⟩ := am_total w (ad_axis w la.1) a
    exact ⟨b,hs_second w ((law au ft a).mp af) (am_star_rev w lm) mi mj lb,
      (law bv ft b).mp (hs_first w af la.1 la.2 lb)⟩)
  exact ⟨am_move w mi am_refl am_refl eq.1,am_move w mj am_refl am_refl eq.2⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Three nonnull mutually perpendicular homogeneous vectors. -/
def hs_frame (Q : X → X → Prop) (e o : X) (sign : Bool) (A B C : X × X) :=
  (¬ hs_form Q e o sign A A o) ∧ (¬ hs_form Q e o sign B B o) ∧
  (¬ hs_form Q e o sign C C o) ∧ hs_form Q e o sign A B o ∧
  hs_form Q e o sign A C o ∧ hs_form Q e o sign B C o

/-- A vector perpendicular to the entire frame has both rows zero.
    No restriction on its own signed norm is needed. -/
theorem hs_frame_zero (w : rw_marked Q e o f M D P) (frame : hs_frame Q e o sign A B C)
    (ua : hs_form Q e o sign U A o) (ub : hs_form Q e o sign U B o)
    (uc : hs_form Q e o sign U C o) : SameRow Q U.1 o ∧ SameRow Q U.2 o := by
  obtain ⟨na,nb,nc,ab,ac,bc⟩ := frame
  obtain ⟨_,_,ax⟩ := hp_resolve w (hs_args w ua).2 A.2
  obtain ⟨_,_,by'⟩ := hp_resolve w (hs_args w ub).2 B.2
  obtain ⟨_,_,cz⟩ := hp_resolve w (hs_args w uc).2 C.2
  obtain ⟨_,_,uv⟩ := hp_resolve w (hs_args w ua).1 U.2
  obtain ⟨T,p,pol⟩ := hp_polar_total w sign ax by'
  have live := hp_live_pole w pol na nb ab
  obtain ⟨_,lc,ly⟩ := hp_complement w pol live cz
    (hs_swap w ac am_star_zero) (hs_swap w bc am_star_zero)
  obtain ⟨_,ku,kx⟩ := hp_complement w pol live uv ua ub
  obtain ⟨r,tc⟩ := hs_total w sign pol.2.2.1.1.1 cz.1.1 p C.2
  have nr : ¬ SameRow Q r o := fun h =>
    nc (hs_first w ((hs_zero w tc).mp h) lc ly (am_zero_right w (ad_axis w lc)))
  obtain ⟨_,kr,_⟩ := am_total w (ad_axis w ku) r
  have k0 := ((am_zero w kr).mp (hs_unique w (hs_first w tc ku kx kr) uc)).resolve_right nr
  exact ⟨(am_zero w ku).mpr (.inl k0),(am_zero w kx).mpr (.inl k0)⟩

theorem hs_frame_compare (w : rw_marked Q e o f M D P) (frame : hs_frame Q e o sign A B C)
    (ua : hs_form Q e o sign U A i) (va : hs_form Q e o sign V A i)
    (ub : hs_form Q e o sign U B j) (vb : hs_form Q e o sign V B j)
    (uc : hs_form Q e o sign U C k) (vc : hs_form Q e o sign V C k) :
    SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2 := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨a,da⟩ := g.reversible.onto V.1 U.1
  obtain ⟨x,dx⟩ := g.reversible.onto V.2 U.2
  have van := hs_frame_zero w frame (U := (a,x))
    (hs_minus_left w ua va da dx (zero i).2) (hs_minus_left w ub vb da dx (zero j).2)
    (hs_minus_left w uc vc da dx (zero k).2)
  exact ⟨g.single ((ag_rows w am_refl van.1 am_refl).mp da) (zero V.1).2,
    g.single ((ag_rows w am_refl van.2 am_refl).mp dx) (zero V.2).2⟩

/-- Evaluation on the three coordinate vectors recovers a, ε b, ε c. -/
theorem hs_basis_read (w : rw_marked Q e o f M D P) (sign : Bool)
    (ax : hp_coords Q e o f (a,b,c) x) (bj : hs_sign Q o sign b j)
    (ck : hs_sign Q o sign c k) :
    hs_form Q e o sign (a,x) (e,o) a ∧ hs_form Q e o sign (a,x) (o,e) j ∧
    hs_form Q e o sign (a,x) (o,f) k := by
  obtain ⟨ha,_,cf,sum⟩ := ax
  obtain ⟨xe,xf⟩ := ap_coordinates w sum cf ha.2.1
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have zz : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  exact ⟨⟨e,a,o,o,am_star_one,am_one_right w ha.1,ap_null w (ra_origin w) x,zz,(zero a).2⟩,
    ⟨o,o,b,j,am_star_zero,am_zero_right w ha.1,xe,bj,(zero j).1⟩,
    ⟨o,o,c,k,am_star_zero,am_zero_right w ha.1,xf,ck,(zero k).1⟩⟩

theorem hs_basis_frame (w : rw_marked Q e o f M D P) (sign : Bool) :
    hs_frame Q e o sign (e,o) (o,e) (o,f) := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have zz : hs_sign Q o sign o o := by
    cases sign with
    | true => exact am_refl
    | false => exact (zero o).1
  obtain ⟨n,en⟩ := hs_sign_total w sign e
  have nn : ¬ SameRow Q n o := fun h => am_one_live w ((hs_sign_zero w en).mp h)
  have ax : hp_coords Q e o f (e,o,o) o :=
    ⟨⟨am_unit,am_null w,am_null w⟩,o,am_zero_left,(zero o).1⟩
  have by' : hp_coords Q e o f (o,e,o) e :=
    ⟨⟨am_null w,am_unit,am_null w⟩,o,am_zero_left,(zero e).2⟩
  have cz : hp_coords Q e o f (o,o,e) f :=
    ⟨⟨am_null w,am_null w,am_unit⟩,f,am_one_left,(zero f).1⟩
  obtain ⟨aa,ab,ac⟩ := hs_basis_read w sign ax zz zz
  obtain ⟨_,bb,bc⟩ := hs_basis_read w sign by' en zz
  have cc := (hs_basis_read w sign cz zz en).2.2
  exact ⟨fun h => am_one_live w (hs_unique w aa h),fun h => nn (hs_unique w bb h),
    fun h => nn (hs_unique w cc h),ab,ac,bc⟩

/-- Every triple of scalar rows occurs as the three readings with the
    coordinate vectors on the left, by the adjoint identity. -/
theorem hs_basis_solve (w : rw_marked Q e o f M D P) (sign : Bool)
    (ri : Aligned Q e i) (rj : Aligned Q e j) (rk : Aligned Q e k) :
    ∃ A : X × X, Aligned Q e A.1 ∧ hs_form Q e o sign (e,o) A i ∧
      hs_form Q e o sign (o,e) A j ∧ hs_form Q e o sign (o,f) A k := by
  obtain ⟨a,_,ia,_⟩ := am_star_total w ri
  obtain ⟨m,_,jm,_⟩ := am_star_total w rj
  obtain ⟨n,_,kn,_⟩ := am_star_total w rk
  obtain ⟨b,mb⟩ := hs_sign_total w sign m
  obtain ⟨c,nc⟩ := hs_sign_total w sign n
  have axes : hp_axes Q e (a,b,c) := ⟨am_star_axis w (am_star_rev w ia),
    hs_sign_axis w (am_star_axis w (am_star_rev w jm)) mb,
    hs_sign_axis w (am_star_axis w (am_star_rev w kn)) nc⟩
  obtain ⟨x,ax⟩ := hp_coords_total w axes
  obtain ⟨ai,aj,ak⟩ := hs_basis_read w sign ax (hs_reverse_sign w mb) (hs_reverse_sign w nc)
  exact ⟨(a,x),axes.1,hs_swap w ai (am_star_rev w ia),hs_swap w aj (am_star_rev w jm),
    hs_swap w ak (am_star_rev w kn)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Every legal input participates. No choice of a function on labels. -/
def hs_defined (Q : X → X → Prop) (e : X) (R : (X × X) → (X × X) → Prop) :=
  ∀ A : X × X, Aligned Q e A.1 → ∃ U, R A U

/-- Allow another name for either of the two output rows. -/
def hs_close (Q : X → X → Prop) (R : (X × X) → (X × X) → Prop) (A U : X × X) :=
  ∃ V, R A V ∧ SameRow Q V.1 U.1 ∧ SameRow Q V.2 U.2

theorem hs_include (h : R A U) : hs_close Q R A U := ⟨U,h,am_refl,am_refl⟩

theorem hs_move (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o sign a x b y r)
    (ac : SameRow Q a c) (xu : SameRow Q x u) (bd : SameRow Q b d) (yv : SameRow Q y v) :
    hs_pair Q e o sign c u d v r := by
  obtain ⟨i,j,k,t,bi,ai,xy,kt,jt⟩ := h
  exact ⟨i,j,k,t,am_star_move w bi bd am_refl,am_move w ai ac am_refl am_refl,
    ap_compat w xy xu yv am_refl,kt,jt⟩

theorem hs_close_law (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R) :
    hs_reversal Q e o sign (hs_close Q R) := by
  rintro A B U V ⟨_,au,h,i⟩ ⟨_,bv,j,k⟩ r
  exact (law au bv r).trans ⟨fun g => hs_move w g j k h i,
    fun g => hs_move w g (am_rev j) (am_rev k) (am_rev h) (am_rev i)⟩

theorem hs_frame_image (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (frame : hs_frame Q e o sign A B C) (au : R A U) (bv : R B V) (cw : R C W) :
    hs_frame Q e o sign U V W := by
  obtain ⟨na,nb,nc,ab,ac,bc⟩ := frame
  exact ⟨fun g => na ((law au au o).mpr g),fun g => nb ((law bv bv o).mpr g),
    fun g => nc ((law cw cw o).mpr g),hs_swap w ((law au bv o).mp ab) am_star_zero,
    hs_swap w ((law au cw o).mp ac) am_star_zero,hs_swap w ((law bv cw o).mp bc) am_star_zero⟩

/-- Three images suffice to reconstruct a preimage on rows. Totality is
    used once more at the reconstructed input. -/
theorem hs_cover (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (all : hs_defined Q e R) : hs_onto Q e (hs_close Q R) := by
  obtain ⟨U,au⟩ := all (e,o) am_unit
  obtain ⟨V,bv⟩ := all (o,e) (am_null w)
  obtain ⟨W,cw⟩ := all (o,f) (am_null w)
  have frame := hs_frame_image w law (hs_basis_frame w sign) au bv cw
  intro T rt
  obtain ⟨i,tu⟩ := hs_total w sign rt (hs_image_axis w law au am_unit) T.2 U.2
  obtain ⟨j,tv⟩ := hs_total w sign rt (hs_image_axis w law bv (am_null w)) T.2 V.2
  obtain ⟨k,tw⟩ := hs_total w sign rt (hs_image_axis w law cw (am_null w)) T.2 W.2
  obtain ⟨A,ra,ai,aj,ak⟩ := hs_basis_solve w sign (hs_axis w tu) (hs_axis w tv) (hs_axis w tw)
  obtain ⟨Z,az⟩ := all A ra
  exact ⟨A,ra,Z,az,hs_frame_compare w frame (U := Z) (V := T)
    ((law au az i).mp ai) tu ((law bv az j).mp aj) tv ((law cw az k).mp ak) tw⟩

/-- Row equality is both preserved and reflected. In particular the
    result is single valued on rows even for a many-valued relation. -/
theorem hs_row_iff (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (all : hs_defined Q e R) (ra : Aligned Q e A.1) (rb : Aligned Q e B.1)
    (au : R A U) (bv : R B V) :
    SameRow Q A.1 B.1 ∧ SameRow Q A.2 B.2 ↔ SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2 := by
  constructor
  · rintro ⟨ab,xy⟩
    apply hs_compare w sign (U := U) (V := V) (hs_image_axis w law au ra) (hs_image_axis w law bv rb)
    intro T rt
    obtain ⟨C,rc,ct⟩ := hs_cover w law all T rt
    obtain ⟨r,ac⟩ := hs_total w sign ra rc A.2 C.2
    have closedLaw : hs_reversal Q e o sign (hs_close Q R) := hs_close_law w law
    exact ⟨r,(closedLaw (hs_include au) ct r).mp ac,
      (closedLaw (hs_include bv) ct r).mp (hs_move w ac ab xy am_refl am_refl)⟩
  rintro ⟨uv,pq⟩
  apply hs_compare w sign (U := A) (V := B) ra rb
  intro C rc
  obtain ⟨T,ct⟩ := all C rc
  obtain ⟨r,ca⟩ := hs_total w sign rc ra C.2 A.2
  exact ⟨r,ca,(law ct bv r).mpr (hs_move w ((law ct au r).mp ca) uv pq am_refl am_refl)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R : (X × X) → (X × X) → Prop}

def hs_preserves (Q : X → X → Prop) (e o : X) (sign : Bool)
    (R : (X × X) → (X × X) → Prop) :=
  ∀ {A B U V}, R A U → R B V → ∀ r, hs_form Q e o sign A B r ↔ hs_form Q e o sign U V r

/-- For a total action, row bijectivity, addition and scalar transport.
    J is the adjoint for reversal and row agreement for preservation. -/
def hs_rigid (Q : X → X → Prop) (e o : X) (R : (X × X) → (X × X) → Prop)
    (J : X → X → Prop) :=
  hs_onto Q e (hs_close Q R) ∧
  (∀ A B U V : X × X, Aligned Q e A.1 → Aligned Q e B.1 → R A U → R B V →
    (SameRow Q A.1 B.1 ∧ SameRow Q A.2 B.2 ↔ SameRow Q U.1 V.1 ∧ SameRow Q U.2 V.2)) ∧
  (∀ A B C U V W : X × X, Aligned Q e A.1 → Aligned Q e B.1 → R A U → R B V → R C W →
    IntrinsicSum Q A.1 B.1 C.1 → IntrinsicSum Q A.2 B.2 C.2 →
    IntrinsicSum Q U.1 V.1 W.1 ∧ IntrinsicSum Q U.2 V.2 W.2) ∧
  (∀ A B U V : X × X, ∀ l m, Aligned Q e A.1 → R A U → R B V →
    J l m → hs_smul Q e o l A B → hs_smul Q e o m U V)

theorem hs_reversing_rigid (w : rw_marked Q e o f M D P) (law : hs_reversal Q e o sign R)
    (all : hs_defined Q e R) : hs_rigid Q e o R (am_star Q e o) := by
  have cover := hs_cover w law all
  have closedLaw : hs_reversal Q e o sign (hs_close Q R) := hs_close_law w law
  refine ⟨cover,fun _ _ _ _ => hs_row_iff w law all,?_,?_⟩
  · intro A B C U V W ra rb au bv cw ab xy
    exact hs_force_sum w closedLaw cover ra rb (hs_include au) (hs_include bv) (hs_include cw) ab xy
  intro A B U V l m ra au bv lm la
  exact hs_force_scale w closedLaw cover ra (hs_include au) (hs_include bv) lm la

/-- Compose on the input side with the recovered mirror. Both factors
    reverse the pairing, so the two conjugations on a scalar cancel. -/
theorem hs_preserving_rigid (w : rw_marked Q e o f M D P) (law : hs_preserves Q e o sign R)
    (all : hs_defined Q e R) : hs_rigid Q e o R (SameRow Q) := by
  let S := fun A U : X × X => ∃ B, hs_mirror Q e o f A B ∧ R B U
  have mir : hs_reversal Q e o sign (hs_mirror Q e o f) := hs_mirror_law w sign
  have total : hs_defined Q e (hs_mirror Q e o f) := fun A => hs_mirror_total w (A := A)
  have rev : hs_reversal Q e o sign S := by
    rintro A B U V ⟨_,ac,cu⟩ ⟨_,bd,dv⟩ r
    exact (mir ac bd r).trans (law dv cu r)
  have full : hs_defined Q e S := by
    intro A ra
    obtain ⟨B,ab⟩ := total A ra
    obtain ⟨U,bu⟩ := all B (hs_image_axis w mir ab ra)
    exact ⟨U,B,ab,bu⟩
  obtain ⟨cover,rows,add,mul⟩ := hs_reversing_rigid w rev full
  have link {A B U : X × X} (ab : hs_mirror Q e o f A B) (au : R A U) : S B U :=
    ⟨A,hs_mirror_back w ab,au⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro U ru
    obtain ⟨A,ra,V,⟨B,ab,bv⟩,eq⟩ := cover U ru
    exact ⟨B,hs_image_axis w mir ab ra,V,bv,eq⟩
  · intro A B U V ra rb au bv
    obtain ⟨F,af⟩ := total A ra
    obtain ⟨G,bg⟩ := total B rb
    exact (hs_row_iff w mir total ra rb af bg).trans
      (rows F G U V (hs_image_axis w mir af ra) (hs_image_axis w mir bg rb) (link af au) (link bg bv))
  · intro A B C U V W ra rb au bv cw ab xy
    obtain ⟨F,af⟩ := total A ra
    obtain ⟨G,bg⟩ := total B rb
    obtain ⟨T,ct⟩ := total C (an_sum_axis w ra rb ab)
    obtain ⟨fg,pq⟩ := hs_force_sum w mir (hs_mirror_onto w) ra rb af bg ct ab xy
    exact add F G T U V W (hs_image_axis w mir af ra) (hs_image_axis w mir bg rb)
      (link af au) (link bg bv) (link ct cw) fg pq
  intro A B U V l m ra au bv lm la
  obtain ⟨F,af⟩ := total A ra
  obtain ⟨G,bg⟩ := total B (am_closed w la.1 ra)
  obtain ⟨k,_,lk,_⟩ := am_star_total w (ad_axis w la.1)
  have kf := hs_force_scale w mir (hs_mirror_onto w) ra af bg lk la
  exact mul F G U V k m (hs_image_axis w mir af ra) (link af au) (link bg bv)
    (am_star_move w (am_star_rev w lk) am_refl lm) kf

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G H I J N S T U V W Y Z : X × X × X}
variable {R : (X × X) → (X × X) → Prop}

/-- Transport the same ordered cells, keeping the original witnesses
    for cubing and reciprocal, even at zero. -/
theorem hp_ordered_cells (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : ∀ sign, hs_preserves Q e o sign R) (xu : R (e,x) (e,u)) (yv : R (e,y) (e,v)) :
    (rball Q e o x ↔ rball Q e o u) ∧
    (∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z) := by
  obtain ⟨i,xx⟩ := hs_total w false am_unit am_unit x x
  have uu := (law false xu xu i).mp xx
  refine ⟨(hs_ball w xx).trans (hs_ball w uu).symm,?_,?_⟩
  · intro z
    refine ((first x y z).trans (hs_compact w)).trans
      (Iff.trans ?_ ((first u v z).trans (hs_compact w)).symm)
    exact ⟨fun ⟨r,h,g⟩ => ⟨r,(law true xu yv r).mp h,g⟩,
      fun ⟨r,h,g⟩ => ⟨r,(law true xu yv r).mpr h,g⟩⟩
  intro z
  refine ((second x y z).trans (hs_partner w)).trans
    (Iff.trans ?_ ((second u v z).trans (hs_partner w)).symm)
  exact ⟨fun ⟨r,t,h,g⟩ => ⟨r,t,(law false xu yv r).mp h,g⟩,
    fun ⟨r,t,h,g⟩ => ⟨r,t,(law false xu yv r).mpr h,g⟩⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- The four response tests leave one self-adjoint scalar. Move
    the scalar from the coefficient of the displacement to its first
    label. This includes the identically zero coefficient. -/
theorem hs_response_scale (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) :
    ∃ r, am_star Q e o r r ∧ ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t := by
  obtain ⟨r,rr,scale⟩ := rpb_scalar w p
  refine ⟨r,rr,?_⟩
  intro x u y v t rx m
  obtain ⟨i,b,coef,ix,vb⟩ := rpb_include w p m
  obtain ⟨a,vy,_⟩ := ap_total w v y
  obtain ⟨_,au,_⟩ := am_total w vy.1 u
  have eq := am_assoc w (scale coef vy) rx ix au
  exact ⟨a,b,vy,am_move w au am_refl am_refl (am_rev eq),vb⟩

/-- Local comparison against the canonical displacement suffices.
    No global inverse of the label scaling is needed. -/
theorem hs_scaled_action (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_action Q Z x y v z ↔ rf_action Q (rmv Q e o) u y v z := by
  constructor
  · rintro ⟨t,vt,read⟩
    refine ⟨t,move rx vt,?_⟩
    intro k i j ti kj
    obtain ⟨a,ta⟩ := p.1 x y t
    obtain ⟨b,kb⟩ := p.1 x y k
    have ai := rmv_unique w (move rx ta) ti
    have bj := rmv_unique w (move rx kb) kj
    intro B test h
    have s := (read ta kb) B test h
    have s' := test.1 a b i (fun _ _ g _ => ai g) s
    exact test.2.1 i b j (fun _ _ g _ => bj g) s'
  rintro ⟨t,vt,read⟩
  obtain ⟨a,va⟩ := p.1 x y v
  have at' := rmv_unique w (move rx va) vt
  refine ⟨a,va,?_⟩
  intro k i j ai kj
  exact read (rmv_change w (move rx ai) am_refl am_refl at' am_refl) (move rx kj)

theorem hs_scaled_read (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_reproduce Q (rf_action Q Z x y) v z ↔
      rf_reproduce Q (rf_action Q (rmv Q e o) u y) v z := by
  constructor
  · intro read k i j vi kj
    exact read ((hs_scaled_action w p move rx).mpr vi) ((hs_scaled_action w p move rx).mpr kj)
  intro read k i j vi kj
  exact read ((hs_scaled_action w p move rx).mp vi) ((hs_scaled_action w p move rx).mp kj)

theorem hs_scaled_value (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_value Q Z e x y z ↔ ac_compact Q e o u y z :=
  (hs_scaled_read w p move rx).trans (raq_compact w (raq_canonical w))

theorem hs_scaled_inverse (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) (c : ac_compact Q e o u y a) :
    rf_inverse Q (rf_action Q Z x y) e z ↔ ac_recip Q e o a z := by
  refine Iff.trans ?_ (raq_inverse w (raq_canonical w) c)
  constructor
  · rintro (⟨blank,read⟩|read)
    · exact .inl ⟨blank,(hs_scaled_read w p move rx).mp read⟩
    exact .inr ((hs_scaled_read w p move rx).mp read)
  rintro (⟨blank,read⟩|read)
  · exact .inl ⟨blank,(hs_scaled_read w p move rx).mpr read⟩
  exact .inr ((hs_scaled_read w p move rx).mpr read)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- A cycle determines the opposite of the scaled point. Cancellation
    of the coefficient would lose the stationary case. -/
theorem hs_cycle_scaled (w : rw_marked Q e o f M D P)
    (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) (rt : am_mul Q e o r t v)
    (c : rf_cycle Q Z x t) : IntrinsicSum Q u v o := by
  obtain ⟨k,i,a,b,ik,ak,ia,ab,bi⟩ := c
  exact (raq_back w ik ak (move rx ia) (move rt ab)).mp bi

theorem hs_scaled_opposite (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) (xt : IntrinsicSum Q x t o) :
    rf_inverse Q (rf_action Q Z t y) e z ↔ ac_partner Q e o u y z := by
  have ra := ad_axis w rx
  obtain ⟨v,rt,_⟩ := am_total w ra t
  have uv := ag_distrib w xt rx rt (am_zero_right w ra)
  obtain ⟨_,c,_⟩ := (ac_total w v y).1
  exact (hs_scaled_inverse w p move rt c).trans (ac_dual_iff w uv c).symm

theorem hs_scaled_partner (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (rx : am_mul Q e o r x u) :
    rf_partner Q Z e x y z ↔ ac_partner Q e o u y z := by
  constructor
  · rintro ⟨t,cyc,h⟩
    obtain ⟨v,rt,_⟩ := am_total w (ad_axis w rx) t
    have uv := hs_cycle_scaled w move rx rt cyc
    obtain ⟨_,c,_⟩ := (ac_total w v y).1
    exact (ac_dual_iff w uv c).mpr ((hs_scaled_inverse w p move rt c).mp h)
  intro h
  obtain ⟨t,xt,_⟩ := (an_group w).inverse x
  exact ⟨t,rax_cycle w p xt,(hs_scaled_opposite w p move rx xt).mpr h⟩

/-- The reverse channel can use an additive opposite with no cycle
    predicate. This equivalence precedes the proof of unit scale. -/
theorem hs_opposite_read (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) :
    rf_partner Q Z e x y z ↔ ∃ t, IntrinsicSum Q x t o ∧ rf_inverse Q (rf_action Q Z t y) e z := by
  obtain ⟨_,rr,move⟩ := hs_response_scale w p
  obtain ⟨_,rx,_⟩ := am_total w (am_star_axis w rr) x
  constructor
  · intro h
    obtain ⟨t,xt,_⟩ := (an_group w).inverse x
    exact ⟨t,xt,(hs_scaled_opposite w p move rx xt).mpr ((hs_scaled_partner w p move rx).mp h)⟩
  rintro ⟨t,xt,h⟩
  exact ⟨t,rax_cycle w p xt,h⟩

/-- One readout, selected by contact at the unit. The opposite is
    computed by the intrinsic sum. There is no coefficient condition,
    cycle clause, other table, or prescribed power in this test. -/
def hs_channel (Q : X → X → Prop) (e o : X) (Z : X → X → X → X → Prop)
    (K : X → X → X → Prop) :=
  (¬ Q e e ∧ ∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∨
  (Q e e ∧ ∀ x y z, K x y z ↔ ∃ t, IntrinsicSum Q x t o ∧ rf_inverse Q (rf_action Q Z t y) e z)

theorem hs_channel_raw (w : rw_marked Q e o f M D P) (p : rpb_test Q o Z) :
    hs_channel Q e o Z K ↔
      (¬ Q e e ∧ ∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∨
      (Q e e ∧ ∀ x y z, K x y z ↔ rf_partner Q Z e x y z) := by
  constructor
  · rintro (k|⟨on,h⟩)
    · exact .inl k
    exact .inr ⟨on,fun x y z => (h x y z).trans (hs_opposite_read w p).symm⟩
  rintro (k|⟨on,h⟩)
  · exact .inl k
  exact .inr ⟨on,fun x y z => (h x y z).trans (hs_opposite_read w p)⟩

theorem hs_channel_output (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    (¬ Q e e ∧ ∀ y z, K x y z ↔ ac_compact Q e o u y z) ∨
    (Q e e ∧ ∀ y z, K x y z ↔ ac_partner Q e o u y z) := by
  rcases (hs_channel_raw w p).mp h with ⟨off,k⟩|⟨on,l⟩
  · exact .inl ⟨off,fun y z => (k x y z).trans (hs_scaled_value w p move rx)⟩
  exact .inr ⟨on,fun y z => (l x y z).trans (hs_scaled_partner w p move rx)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- Read one table consistently in either direction. The direction is
    shared by all entries. Nothing tests for contact at the unit. -/
def hs_either (Q : X → X → Prop) (e o : X) (Z : X → X → X → X → Prop)
    (K : X → X → X → Prop) :=
  (∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∨
  (∀ x y z, K x y z ↔ ∃ t, IntrinsicSum Q x t o ∧ rf_inverse Q (rf_action Q Z t y) e z)

theorem hs_forget_direction (h : hs_channel Q e o Z K) : hs_either Q e o Z K :=
  h.imp And.right And.right

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- No choice of direction is needed to get an output at every cell. -/
theorem hs_either_total (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_either Q e o Z K) (x y : X) : ∃ z, K x y z := by
  obtain ⟨_,rr,move⟩ := hs_response_scale w p
  obtain ⟨u,rx,_⟩ := am_total w (am_star_axis w rr) x
  rcases h with k|l
  · obtain ⟨z,c,_⟩ := (ac_total w u y).1
    exact ⟨z,(k x y z).mpr ((hs_scaled_value w p move rx).mpr c)⟩
  obtain ⟨z,c,_⟩ := (ac_total w u y).2
  exact ⟨z,(l x y z).mpr ((hs_opposite_read w p).mp ((hs_scaled_partner w p move rx).mpr c))⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- The loop test selects which zero output detects the incoming
    contact. Every returned name of that output has the same test. -/
theorem hs_scaled_zero (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    (K x y o ↔ Q u y) ∧ ∀ z, K x y z → (SameRow Q z o ↔ Q u y) := by
  rcases hs_channel_output w p move h rx with ⟨off,k⟩|⟨on,l⟩
  · exact ⟨(k y o).trans (((ac_vanish w).2 off).1 u y),
      fun z v => (ac_compact_zero w ((k y z).mp v)).2 off⟩
  exact ⟨(l y o).trans (((ac_vanish w).1 on).1 u y),
    fun z v => (ac_partner_zero w ((l y z).mp v)).1 on⟩

/-- A constant row occurs exactly when its scaled index vanishes.
    Testing at the blank column rules out a constant zero output. -/
theorem hs_scaled_constant (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    ((∃ i, ConstantRow K x i) → SameRow Q u o) ∧
    (SameRow Q u o → ConstantRow K x e) := by
  constructor
  · rintro ⟨i,c⟩
    have nz : ¬ SameRow Q i o := fun io =>
      ra_origin w u (w.1 _ _ (((hs_scaled_zero w p move h rx).2 i (c o)).mp io))
    apply (am_is_zero w).mp
    intro y uy
    exact nz (((hs_scaled_zero w p move h rx).2 i (c y)).mpr uy)
  intro uo y
  have ro := am_move w rx am_refl am_refl uo
  rcases hs_channel_output w p move h ro with ⟨_,k⟩|⟨_,l⟩
  · exact (k y e).mpr (ac_unit w (ap_zero w y)).1
  exact (l y e).mpr (ac_unit w (ap_zero w y)).2

theorem hs_scaled_edge (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rx : am_mul Q e o r x u) :
    KernelEdges K x y ↔ SameRow Q r o ∨ Q u y := by
  constructor
  · rintro ⟨z,i,xy,c⟩
    obtain ⟨t,rz,_⟩ := am_total w (ad_axis w rx) z
    have to' := (hs_scaled_constant w p move h rz).1 ⟨i,c⟩
    exact ((am_zero w rz).mp to').imp id ((hs_scaled_zero w p move h rx).2 z xy).mp
  rintro (ro|uy)
  · have zero (t : X) : ConstantRow K t e :=
      (hs_scaled_constant w p move h (x := t) (u := o) (.inl ⟨ro,am_refl⟩)).2 am_refl
    exact ⟨e,e,zero x y,zero e⟩
  exact ⟨o,e,(hs_scaled_zero w p move h rx).1.mpr uy,
    (hs_scaled_constant w p move h (am_zero_right w (ad_axis w rx))).2 am_refl⟩

/-- Exact description of the decoded incidence before calibration.
    The alternate order of the two table indices gives the same test
    because the coefficient is self-adjoint. -/
theorem hs_scaled_links (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rr : am_star Q e o r r) (rx : am_mul Q e o r x u) :
    Links K x y ↔ SameRow Q r o ∨ Q u y := by
  constructor
  · rintro (xy|yx)
    · exact (hs_scaled_edge w p move h rx).mp xy
    obtain ⟨v,ry,_⟩ := am_total w (ad_axis w rx) y
    have swap : Q v x → Q u y := fun vx => (am_adjoint w rr rx ry).mpr (w.1 _ _ vx)
    exact ((hs_scaled_edge w p move h ry).mp yx).imp id swap
  exact fun s => .inl ((hs_scaled_edge w p move h rx).mpr s)

/-- Testing one incident pair at the unit and one missing origin
    contact suffices to fix the coefficient. -/
theorem hs_two_contacts (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rr : am_star Q e o r r)
    (ek : Q e k) (keep : Links K e k) (blank : ¬ Links K o e) : SameRow Q r e := by
  have ra := am_star_axis w rr
  have nz : ¬ SameRow Q r o := fun ro =>
    blank ((hs_scaled_links w p move h rr (am_zero_right w ra)).mpr (.inl ro))
  have rk := ((hs_scaled_links w p move h rr (am_one_right w ra)).mp keep).resolve_left nz
  exact (ac_level w ra am_unit ek).mpr rk

theorem hs_scale_exact (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (move : ∀ {x u y v t}, am_mul Q e o r x u → Z x y v t → rmv Q e o u y v t)
    (h : hs_channel Q e o Z K) (rr : am_star Q e o r r) :
    Equivalent Q (Links K) ↔ SameRow Q r e := by
  constructor
  · intro d
    obtain ⟨k,ke⟩ := (pmx_contact w.1 (ra_step w) w.2.2.2.1).1
    have ek := w.1 _ _ ke
    exact hs_two_contacts w p move h rr ek ((d e k).mp ek)
      (fun hit => ra_origin w e ((d o e).mpr hit))
  intro re x y
  have rx : am_mul Q e o r x x := am_move w am_one_left (am_rev re) am_refl am_refl
  have nz : ¬ SameRow Q r o := fun ro => am_one_live w (am_trans (am_rev re) ro)
  exact Iff.trans ⟨Or.inr,fun a => a.resolve_left nz⟩ (hs_scaled_links w p move h rr rx).symm

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- The response passes the original admissibility test exactly when
    the one output reproduces the incidence. The reverse direction
    works for every origin representative. -/
theorem hs_response_admission (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) :
    Equivalent Q (Links K) ↔ rax_admits Q e Z := by
  constructor
  · intro d
    obtain ⟨r,rr,move⟩ := hs_response_scale w p
    have re := (hs_scale_exact w p move h rr).mp d
    apply (rax_admission w).mpr
    exact ⟨p.1,fun z => move (am_move w am_one_left (am_rev re) am_refl am_refl) z⟩
  intro rule
  have g := (rax_admission w).mp rule
  have move : ∀ {x u y v t}, am_mul Q e o e x u → Z x y v t → rmv Q e o u y v t := by
    intro x u y v t xu z
    have eq := am_congr w am_one_left xu am_refl am_refl
    exact rmv_change w (g.2 z) eq am_refl am_refl am_refl
  exact (hs_scale_exact w p move h am_star_one).mpr am_refl

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {H J R N : X → X → Prop}
variable {Z : X → X → X → X → Prop}

/-- The output that was never tested can be read on exactly the same
    response. Recover the original admission and both output clauses. -/
theorem hs_read_both (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) (d : Equivalent Q (Links K)) :
    rax_admits Q e Z ∧
    ((¬ Q e e ∧ (∀ x y z, K x y z ↔ rf_value Q Z e x y z) ∧
      (∀ x y z, hs_mate K x y z ↔ rf_partner Q Z e x y z)) ∨
     (Q e e ∧ (∀ x y z, hs_mate K x y z ↔ rf_value Q Z e x y z) ∧
      (∀ x y z, K x y z ↔ rf_partner Q Z e x y z))) := by
  have a := (hs_response_admission w p h).mp d
  refine ⟨a,?_⟩
  rcases (hs_channel_raw w p).mp h with ⟨off,k⟩|⟨on,l⟩
  · have s : rax_solution Q e K (rf_partner Q Z e) :=
      rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,Z,a,k,fun _ _ _ => Iff.rfl⟩
    exact .inl ⟨off,k,(hs_mates s).1⟩
  have s : rax_solution Q e (rf_value Q Z e) K :=
    rax_recover.mpr ⟨⟨o,f,M,D,P,w⟩,Z,a,fun _ _ _ => Iff.rfl,l⟩
  exact .inr ⟨on,(hs_mates s).2,l⟩

theorem hs_full_observation (w : rw_marked Q e o f M D P)
    (p : rpb_test Q o Z) (h : hs_channel Q e o Z K) (d : Equivalent Q (Links K)) :
    (¬ Q e e ∧ Concise.ContactInput.observe Q e K (hs_mate K)) ∨
    (Q e e ∧ Concise.ContactInput.observe Q e (hs_mate K) K) := by
  obtain ⟨a,r⟩ := hs_read_both w p h d
  rcases r with ⟨off,k,l⟩|⟨on,k,l⟩
  · exact .inl ⟨off,(rax_literal w).mpr ⟨Z,a,k,l⟩⟩
  exact .inr ⟨on,(rax_literal w).mpr ⟨Z,a,k,l⟩⟩

/-- Existence of a local response at any recovered unit. Only the
    selected output is inspected in the conclusion. -/
theorem hs_face_channel (h : hs_face K) (u : hs_unit K e) :
    ∃ o f M D P Z, rw_marked (Links K) e o f M D P ∧
      rpb_test (Links K) o Z ∧ hs_channel (Links K) e o Z K := by
  rcases hs_face_at h u with ⟨off,s⟩|⟨on,s⟩
  · obtain ⟨⟨o,f,M,D,P,w⟩,Z,a,k,_⟩ := rax_recover.mp s
    exact ⟨o,f,M,D,P,Z,w,(a o (ra_origin w)).1,.inl ⟨off,k⟩⟩
  obtain ⟨⟨o,f,M,D,P,w⟩,Z,a,_,l⟩ := rax_recover.mp s
  have p := (a o (ra_origin w)).1
  exact ⟨o,f,M,D,P,Z,w,p,(hs_channel_raw w p).mpr (.inr ⟨on,l⟩)⟩

/-- Starting with the incidence decoded from the very table being
    tested makes the contact equivalence reflexive. No calibration,
    second output, or cycle is supplied on the right. -/
theorem hs_single_channel :
    hs_face K ↔ ∃ e o f M D P Z, rw_marked (Links K) e o f M D P ∧
      rpb_test (Links K) o Z ∧ hs_channel (Links K) e o Z K := by
  constructor
  · intro h
    obtain ⟨e,u⟩ := hs_face_unit h
    exact ⟨e,hs_face_channel h u⟩
  rintro ⟨e,o,f,M,D,P,Z,w,p,h⟩
  refine ⟨e,⟨o,f,M,D,P,w⟩,?_⟩
  rcases hs_full_observation w p h (fun _ _ => Iff.rfl) with ⟨_,k⟩|⟨_,l⟩
  · exact .inl k
  exact .inr l

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- Every diagonal comparison under either readout fixes its squared
    norm. A pole is included by the uniqueness of extended reciprocal. -/
theorem hs_single_diagonal (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (hit : ∃ z, K x x z ∧ K u u z) (xx : ap_value Q e o x x a) :
    ap_value Q e o u u a := by
  obtain ⟨z,h,g⟩ := hit
  rcases face with k|l
  · obtain ⟨b,v,s⟩ := (k x x z).mp h
    obtain ⟨c,t,q⟩ := (k u u z).mp g
    have cb := hs_fixed_shift w (aq_star w t t) (aq_star w v v) q s
    exact ap_compat w t am_refl am_refl (am_trans cb (ap_unique w v xx))
  obtain ⟨b,i,r,v,bi,s,rz⟩ := (l x x z).mp h
  obtain ⟨c,j,_,t,cj,q,pz⟩ := (l u u z).mp g
  have pr := ac_recip_unique w (hs_inverse_flip w pz) (hs_inverse_flip w rz) am_refl
  have si := ro_difference w (aq_star w v v) am_star_zero bi
  have sj := ro_difference w (aq_star w t t) am_star_zero cj
  have ji := hs_fixed_shift w sj si (hs_shift_move w q am_refl pr) s
  have cb := an_unique w (an_swap w ((ag_rows w am_refl ji am_refl).mp cj)) (an_swap w bi)
  exact ap_compat w t am_refl am_refl (am_trans cb (ap_unique w v xx))

theorem hs_column_reciprocal (w : rw_marked Q e o f M D P)
    (yv : IntrinsicSum Q y v o) (g : ac_partner Q e o x v z) :
    ∃ t, ac_compact Q e o x y t ∧ ac_recip Q e o t z := by
  obtain ⟨u,xu,_⟩ := (an_group w).inverse x
  obtain ⟨t,⟨a,h,s⟩,r⟩ := (hs_opposite_cells w xu).mp g
  exact ⟨t,⟨a,hs_two_negatives w (an_swap w xu) (an_swap w yv) h,s⟩,r⟩

/-- At each column y there is a common target column p for all
    direct comparisons. With the inverse readout we use an image of
    the opposite column, then negate it. No linearity is assumed. -/
theorem hs_single_column (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z)
    (yy : ap_value Q e o y y b) :
    ∃ p, ap_value Q e o p p b ∧
      ∀ {x u}, R x u → ∃ z, ac_compact Q e o x y z ∧ ac_compact Q e o u p z := by
  have diag {i j : X} (ij : R i j) (v : ap_value Q e o i i b) :=
    hs_single_diagonal w face (hits ij ij) v
  rcases face with k|l
  · obtain ⟨p,yp⟩ := all y
    refine ⟨p,diag yp yy,?_⟩
    intro x u xu
    obtain ⟨z,h,g⟩ := hits xu yp
    exact ⟨z,(k x y z).mp h,(k u p z).mp g⟩
  obtain ⟨v,yv,_⟩ := (an_group w).inverse y
  obtain ⟨i,vi⟩ := all v
  obtain ⟨p,ip,_⟩ := (an_group w).inverse i
  refine ⟨p,hs_two_negatives w ip ip (diag vi (hs_two_negatives w yv yv yy)),?_⟩
  intro x u xu
  obtain ⟨z,h,g⟩ := hits xu vi
  obtain ⟨t,xy,tz⟩ := hs_column_reciprocal w yv ((l x v z).mp h)
  obtain ⟨_,up,sz⟩ := hs_column_reciprocal w (an_swap w ip) ((l u i z).mp g)
  have st := ac_recip_unique w (hs_inverse_flip w sz) (hs_inverse_flip w tz) am_refl
  exact ⟨t,xy,(ac_move w am_refl am_refl st).1 up⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Reflection of both input points reverses the ordered cell in each
    returned table. The same output representative can be reused. -/
theorem hs_reflect_cells (w : rw_marked Q e o f M D P)
    (xu : hs_mirror Q e o f (e,x) (e,u)) (yv : hs_mirror Q e o f (e,y) (e,v)) :
    (ac_compact Q e o x y r → ac_compact Q e o v u r) ∧
    (ac_partner Q e o x y s → ac_partner Q e o v u s) := by
  constructor
  · intro h
    obtain ⟨a,ab,ar⟩ := (hs_compact w).mp h
    exact (hs_compact w).mpr ⟨a,(hs_mirror_law w true xu yv a).mp ab,ar⟩
  intro h
  obtain ⟨b,t,ab,bt,ts⟩ := (hs_partner w).mp h
  exact (hs_partner w).mpr ⟨b,t,(hs_mirror_law w false xu yv b).mp ab,bt,ts⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}

/-- Choose the unit representative of the leading coordinate on both
    sides. The construction works on every affine point. -/
theorem hs_affine_mirror (w : rw_marked Q e o f M D P) (x : X) :
    ∃ u, hs_mirror Q e o f (e,x) (e,u) := by
  obtain ⟨i,j,xa⟩ := hp_resolve w am_unit x
  obtain ⟨k,rk,ik,_⟩ := am_star_total w xa.1.2.1
  obtain ⟨l,rl,jl,_⟩ := am_star_total w xa.1.2.2
  have ht : hp_axes Q e (e,k,l) := ⟨am_unit,rk,rl⟩
  obtain ⟨u,tu⟩ := hp_coords_total w ht
  exact ⟨u,i,j,k,l,xa,tu,am_star_one,ik,jl⟩

/-- Every pair measurement is preserved on its own domain. Each oriented
    comparison is carried to the cell with the two indices interchanged. -/
theorem hs_whole_mirror (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xu : hs_mirror Q e o f (e,x) (e,u)) (yv : hs_mirror Q e o f (e,y) (e,v)) :
    (∀ sign q t, hs_read Q e o sign e x e y q t ↔ hs_read Q e o sign e u e v q t) ∧
    (∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z) := by
  have forth (z : X) := hs_reflect_cells w (r := z) (s := z) xu yv
  have back (z : X) := hs_reflect_cells w (r := z) (s := z)
    (hs_mirror_back w yv) (hs_mirror_back w xu)
  exact ⟨fun sign _ _ => hs_reversed_read w (hs_mirror_law w sign) xu yv,
    fun z => (first x y z).trans (Iff.trans ⟨(forth z).1,(back z).1⟩ (first v u z).symm),
    fun z => (second x y z).trans (Iff.trans ⟨(forth z).2,(back z).2⟩ (second v u z).symm)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- Extend an action on the plane by a specified action on the
    leading row. The two uses are row agreement and adjoint. -/
def hs_extend (Q : X → X → Prop) (e : X) (J R : X → X → Prop) (A U : X × X) :=
  Aligned Q e A.1 ∧ J A.1 U.1 ∧ R A.2 U.2

theorem hs_extend_total (all : ∀ x, ∃ u, R x u)
    (scalar : ∀ a, Aligned Q e a → ∃ b, J a b) : hs_defined Q e (hs_extend Q e J R) := by
  intro A ra
  obtain ⟨b,ab⟩ := scalar A.1 ra
  obtain ⟨u,xu⟩ := all A.2
  exact ⟨(b,u),ra,ab,xu⟩

/-- A common output per face is sufficient, even if no representative
    of an output has been selected in advance. -/
theorem hs_table_pair (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → hs_match K L x y u v)
    (xu : R x u) (yv : R y v) : ap_value Q e o x y a ↔ ap_value Q e o u v a :=
  hs_whole_pair w all (by
    intro x y u v h g
    exact hs_match_tables first second (hits h g)) xu yv

theorem hs_extend_pair (w : rw_marked Q e o f M D P)
    (keep : ∀ {x y u v}, R x u → R y v → ∀ a, ap_value Q e o x y a ↔ ap_value Q e o u v a)
    (sign : Bool) : hs_preserves Q e o sign (hs_extend Q e (SameRow Q) R) := by
  rintro A B U V ⟨_,au,xu⟩ ⟨_,bv,yv⟩ r
  constructor
  · rintro ⟨i,j,k,t,bi,ai,xy,kt,jt⟩
    exact ⟨i,j,k,t,am_star_move w bi bv am_refl,am_move w ai au am_refl am_refl,
      (keep xu yv k).mp xy,kt,jt⟩
  rintro ⟨i,j,k,t,bi,ai,uv,kt,jt⟩
  exact ⟨i,j,k,t,am_star_move w bi (am_rev bv) am_refl,am_move w ai (am_rev au) am_refl am_refl,
    (keep xu yv k).mpr uv,kt,jt⟩

/-- The two cubed tables test the full homogeneous forms, provided
    every plane input participates. Neither sign is supplied as a law. -/
theorem hs_table_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u) :
    (∀ {x y u v}, R x u → R y v → hs_match K L x y u v) ↔
      ∀ sign, hs_preserves Q e o sign (hs_extend Q e (SameRow Q) R) := by
  constructor
  · intro hits
    apply hs_extend_pair w
    intro x y u v xu yv a
    exact hs_table_pair w first second all hits xu yv
  intro law x y u v xu yv
  have au : hs_extend Q e (SameRow Q) R (e,x) (e,u) := ⟨am_unit,am_refl,xu⟩
  have bv : hs_extend Q e (SameRow Q) R (e,y) (e,v) := ⟨am_unit,am_refl,yv⟩
  obtain ⟨_,h,g⟩ := hp_ordered_cells w first second law au bv
  exact hs_match_of_cells w first second (fun r => (h r).mp) (fun s => (g s).mp)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- Reflection exchanges the two indices in each cell without changing
    its output. Compose on the output side to reduce a reversal to the
    order-preserving test. -/
theorem hs_table_reflect (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : hs_match K L x y v u)
    (ua : hs_mirror Q e o f (e,u) (e,a)) (vb : hs_mirror Q e o f (e,v) (e,b)) :
    hs_match K L x y a b := by
  obtain ⟨⟨r,xy,vu⟩,s,yx,uv⟩ := h
  obtain ⟨_,keep,other⟩ := hs_whole_mirror w first second vb ua
  exact ⟨⟨r,xy,(keep r).mp vu⟩,s,yx,(other s).mp uv⟩

theorem hs_mirror_after (w : rw_marked Q e o f M D P)
    (au : hs_extend Q e (am_star Q e o) R A U) :
    ∃ W, hs_mirror Q e o f U W ∧ hs_extend Q e (SameRow Q)
      (fun x y => ∃ u, R x u ∧ hs_mirror Q e o f (e,u) (e,y)) A W := by
  obtain ⟨y,uy⟩ := hs_affine_mirror w U.2
  obtain ⟨i,j,k,l,⟨hu,up⟩,⟨hy,yp⟩,_,ik,jl⟩ := uy
  have back := am_star_rev w au.2.1
  have mir : hs_mirror Q e o f U (A.1,y) :=
    ⟨i,j,k,l,⟨⟨am_star_axis w back,hu.2⟩,up⟩,⟨⟨au.1,hy.2⟩,yp⟩,back,ik,jl⟩
  exact ⟨(A.1,y),mir,au.1,am_refl,U.2,au.2.2,i,j,k,l,⟨hu,up⟩,⟨hy,yp⟩,am_star_one,ik,jl⟩

theorem hs_table_reversal (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → hs_match K L x y v u)
    (sign : Bool) : hs_reversal Q e o sign (hs_extend Q e (am_star Q e o) R) := by
  let S := fun x y => ∃ u, R x u ∧ hs_mirror Q e o f (e,u) (e,y)
  have total : ∀ x, ∃ y, S x y := by
    intro x
    obtain ⟨u,xu⟩ := all x
    obtain ⟨y,uy⟩ := hs_affine_mirror w u
    exact ⟨y,u,xu,uy⟩
  have same : ∀ {x y a b}, S x a → S y b → hs_match K L x y a b := by
    rintro x y a b ⟨_,xu,ua⟩ ⟨_,yv,vb⟩
    exact hs_table_reflect w first second (hits xu yv) ua vb
  have keep : hs_preserves Q e o sign (hs_extend Q e (SameRow Q) S) :=
    (hs_table_iff w first second total).mp same sign
  intro A B U V au bv r
  obtain ⟨W,uw,aw⟩ := hs_mirror_after w au
  obtain ⟨Z,vz,bz⟩ := hs_mirror_after w bv
  exact (keep aw bz r).trans (hs_mirror_law w sign vz uw r).symm

theorem hs_reversed_tables (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (law : ∀ sign, hs_reversal Q e o sign (hs_extend Q e (am_star Q e o) R))
    (xu : R x u) (yv : R y v) :
    (∀ z, K x y z ↔ K v u z) ∧ (∀ z, L x y z ↔ L v u z) := by
  have au : hs_extend Q e (am_star Q e o) R (e,x) (e,u) := ⟨am_unit,am_star_one,xu⟩
  have bv : hs_extend Q e (am_star Q e o) R (e,y) (e,v) := ⟨am_unit,am_star_one,yv⟩
  constructor
  · intro z
    refine ((first x y z).trans (hs_compact w)).trans
      (Iff.trans ?_ ((first v u z).trans (hs_compact w)).symm)
    exact ⟨fun ⟨r,h,g⟩ => ⟨r,(law true au bv r).mp h,g⟩,
      fun ⟨r,h,g⟩ => ⟨r,(law true au bv r).mpr h,g⟩⟩
  intro z
  refine ((second x y z).trans (hs_partner w)).trans
    (Iff.trans ?_ ((second v u z).trans (hs_partner w)).symm)
  exact ⟨fun ⟨r,t,h,g⟩ => ⟨r,t,(law false au bv r).mp h,g⟩,
    fun ⟨r,t,h,g⟩ => ⟨r,t,(law false au bv r).mpr h,g⟩⟩

theorem hs_table_reverse_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u) :
    (∀ {x y u v}, R x u → R y v → hs_match K L x y v u) ↔
      ∀ sign, hs_reversal Q e o sign (hs_extend Q e (am_star Q e o) R) := by
  refine ⟨fun hits => hs_table_reversal w first second all hits,?_⟩
  intro law x y u v xu yv
  obtain ⟨h,g⟩ := hs_reversed_tables w first second law xu yv
  exact hs_match_of_cells w first second (fun r => (h r).mp) (fun s => (g s).mp)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C E F G T U V W Z : X × X}
variable {R J : X → X → Prop}

/-- Restrict the consequences of homogeneous rigidity to points, using
    representatives with leading entry zero. Coverage is on rows. -/
theorem hs_plane_rigid (w : rw_marked Q e o f M D P)
    (all : ∀ x, ∃ u, R x u) (zero : J o o)
    (law : hs_rigid Q e o (hs_extend Q e J R) J) :
    (∀ u, ∃ x v, R x v ∧ SameRow Q v u) ∧
    (∀ x y u v, R x u → R y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
    (∀ x y z u v p, R x u → R y v → R z p → (IntrinsicSum Q x y z ↔ IntrinsicSum Q u v p)) ∧
    (∀ a b x y u v, Aligned Q e a → J a b → R x u → R y v →
      (am_mul Q e o a x y ↔ am_mul Q e o b u v)) := by
  obtain ⟨cover,rows,add,mul⟩ := law
  have g := an_group w
  have ro := am_null w
  have oo := (g.reversible.toProbeSum.zero g.origin o).1
  have lift {x u : X} (xu : R x u) : hs_extend Q e J R (o,x) (o,u) := ⟨ro,zero,xu⟩
  have eq {x y u v : X} (xu : R x u) (yv : R y v) : SameRow Q x y ↔ SameRow Q u v := by
    have h := rows _ _ _ _ ro ro (lift xu) (lift yv)
    exact ⟨fun r => (h.mp ⟨am_refl,r⟩).2,fun r => (h.mpr ⟨am_refl,r⟩).2⟩
  have sum {x y z u v p : X} (xu : R x u) (yv : R y v) (zp : R z p) (s : IntrinsicSum Q x y z) :
      IntrinsicSum Q u v p :=
    (add _ _ _ _ _ _ ro ro (lift xu) (lift yv) (lift zp) oo s).2
  have scale {a b x y u v : X} (ab : J a b) (xu : R x u) (yv : R y v) (m : am_mul Q e o a x y) :
      am_mul Q e o b u v :=
    (mul _ _ _ _ a b ro (lift xu) (lift yv) ab ⟨am_zero_right w (ad_axis w m),m⟩).2
  refine ⟨?_,fun _ _ _ _ => eq,?_,?_⟩
  · intro u
    obtain ⟨A,_,V,h,_,vu⟩ := cover (o,u) ro
    exact ⟨A.2,V.2,h.2.2,vu⟩
  · intro x y z u v p xu yv zp
    refine ⟨sum xu yv zp,?_⟩
    intro uv
    obtain ⟨t,xy⟩ := g.reversible.toProbeSum.total x y
    obtain ⟨r,tr⟩ := all t
    have tz := (eq tr zp).mpr (g.single (sum xu yv tr xy) uv)
    exact (ag_rows w am_refl am_refl tz).mp xy
  intro a b x y u v ra ab xu yv
  refine ⟨scale ab xu yv,?_⟩
  intro bu
  obtain ⟨t,ax,_⟩ := am_total w ra x
  obtain ⟨r,tr⟩ := all t
  have ty := (eq tr yv).mpr (am_congr w (scale ab xu tr ax) bu am_refl am_refl)
  exact am_move w ax am_refl am_refl ty

theorem hs_extend_defined (w : rw_marked Q e o f M D P) (all : ∀ x, ∃ u, R x u) :
    hs_defined Q e (hs_extend Q e (SameRow Q) R) ∧
    hs_defined Q e (hs_extend Q e (am_star Q e o) R) := by
  refine ⟨hs_extend_total all (fun a _ => ⟨a,am_refl⟩),hs_extend_total all ?_⟩
  intro a ra
  obtain ⟨b,_,ab,_⟩ := am_star_total w ra
  exact ⟨b,ab⟩

/-- No linearity, homogeneity, injectivity or surjectivity is a premise
    of either implication. The leading row is fixed or conjugated. -/
theorem hs_table_rigid (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u) :
    ((∀ {x y u v}, R x u → R y v → hs_match K L x y u v) →
      hs_rigid Q e o (hs_extend Q e (SameRow Q) R) (SameRow Q)) ∧
    ((∀ {x y u v}, R x u → R y v → hs_match K L x y v u) →
      hs_rigid Q e o (hs_extend Q e (am_star Q e o) R) (am_star Q e o)) := by
  obtain ⟨total,other⟩ := hs_extend_defined w all
  exact ⟨fun h => hs_preserving_rigid w ((hs_table_iff w first second all).mp h true) total,
    fun h => hs_reversing_rigid w ((hs_table_reverse_iff w first second all).mp h true) other⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- The unhalved self-adjoint component. -/
def hs_trace (Q : X → X → Prop) (e o a t : X) :=
  ∃ b, am_star Q e o a b ∧ IntrinsicSum Q a b t

theorem hs_trace_total (w : rw_marked Q e o f M D P) (ra : Aligned Q e a) :
    ∃ t, hs_trace Q e o a t := by
  obtain ⟨b,_,ab,_⟩ := am_star_total w ra
  obtain ⟨t,s⟩ := (an_group w).reversible.toProbeSum.total a b
  exact ⟨t,b,ab,s⟩

theorem hs_trace_axis (w : rw_marked Q e o f M D P) (h : hs_trace Q e o a t) :
    Aligned Q e a ∧ am_star Q e o t t := by
  obtain ⟨b,ab,s⟩ := h
  exact ⟨am_star_axis w ab,ap_star_add w ab (am_star_rev w ab) s (an_swap w s)⟩

theorem hs_trace_move (w : rw_marked Q e o f M D P) (h : hs_trace Q e o a t)
    (ab : SameRow Q a b) (tu : SameRow Q t u) : hs_trace Q e o b u := by
  obtain ⟨c,ac,s⟩ := h
  exact ⟨c,am_star_move w ac ab am_refl,(ag_rows w ab am_refl tu).mp s⟩

theorem hs_trace_unique (w : rw_marked Q e o f M D P) (h : hs_trace Q e o a t)
    (k : hs_trace Q e o b u) (ab : SameRow Q a b) : SameRow Q t u := by
  obtain ⟨c,ac,s⟩ := h
  obtain ⟨d,bd,r⟩ := k
  exact (an_group w).single ((ag_rows w ab (am_star_congr w ac bd ab) am_refl).mp s) r

/-- Equal traces, before and after multiplication by the same
    non-self-adjoint scalar, force the two rows to coincide. -/
theorem hs_trace_separates (w : rw_marked Q e o f M D P)
    (ij : am_star Q e o i j) (ne : ¬ SameRow Q i j)
    (a₀ : hs_trace Q e o a t) (b₀ : hs_trace Q e o b t)
    (ia : am_mul Q e o i a x) (ib : am_mul Q e o i b y)
    (a₁ : hs_trace Q e o x u) (b₁ : hs_trace Q e o y u) : SameRow Q a b := by
  obtain ⟨p,ap,pa⟩ := a₀
  obtain ⟨q,bq,qb⟩ := b₀
  obtain ⟨r,xr,rx⟩ := a₁
  obtain ⟨s,ys,sy⟩ := b₁
  obtain ⟨d,bd⟩ := (an_group w).reversible.onto b a
  have rd := az_diff_axis w (am_star_axis w bq) (am_star_axis w ap) bd
  have pd := az_difference w pa qb bd
  obtain ⟨k,ik,_⟩ := am_total w (am_star_axis w ij) d
  have rk := az_difference w rx sy (ag_distrib w bd ib ik ia)
  obtain ⟨v,jp,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) p
  obtain ⟨z,jq,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) q
  obtain ⟨l,jd,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) d
  have rv := am_star_congr w xr (ac_star_product w ij ap ia jp) am_refl
  have sz := am_star_congr w ys (ac_star_product w ij bq ib jq) am_refl
  have kl := (an_group w).cancel ((ag_rows w rv am_refl sz).mp rk)
    (ag_distrib w pd jp jd jq) am_refl
  rcases hs_row_cases w d o with zero|live
  · exact (an_group w).single ((ag_rows w am_refl zero am_refl).mp bd)
      ((an_group w).reversible.toProbeSum.zero (ra_origin w) b).2
  exact (ne ((am_cancel w live (aq_comm w ik rd) (aq_comm w jd rd)).mpr kl)).elim

/-- Write T = q + q* and N = q q*. If a is multiplied by q twice,
    its successive traces u,v,k satisfy N u + k = T v. -/
theorem hs_trace_step (w : rw_marked Q e o f M D P)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n)
    (qa : am_mul Q e o q a r) (qr : am_mul Q e o q r s)
    (au : hs_trace Q e o a u) (rv : hs_trace Q e o r v) (sk : hs_trace Q e o s k)
    (nu : am_mul Q e o n u x) (tv : am_mul Q e o t v y) : IntrinsicSum Q x k y := by
  obtain ⟨b,ab,ba⟩ := au
  obtain ⟨c,rc,cr⟩ := rv
  obtain ⟨d,sd,ds⟩ := sk
  have rp := am_star_axis w (am_star_rev w qp)
  have rt := ad_axis w tv
  obtain ⟨g,pb,_⟩ := am_total w rp b
  obtain ⟨h,pc,_⟩ := am_total w rp c
  have bc := am_move w pb am_refl am_refl
    (am_star_congr w (ac_star_product w qp ab qa pb) rc am_refl)
  have cd := am_move w pc am_refl am_refl
    (am_star_congr w (ac_star_product w qp rc qr pc) sd am_refl)
  obtain ⟨l,pr,_⟩ := am_total w rp r
  obtain ⟨m,qc,_⟩ := am_total w (ad_axis w qa) c
  have lm := ag_distrib w ba (am_compose w (aq_comm w qn rp) qa pr)
    (am_compose w qn bc qc) nu
  obtain ⟨i,tr,_⟩ := am_total w rt r
  obtain ⟨j,tc,_⟩ := am_total w rt c
  exact raq_medial w (ad_right w (an_group w) (an_swap w qt) pr qr tr)
    (ad_right w (an_group w) qt qc cd tc) lm ds (ag_distrib w cr tr tc tv)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Reconstruct the squared norm from the two unhalved components.
    All additions and multiplications are on scalar rows. -/
def hs_trace_norm (Q : X → X → Prop) (e o t s n : X) :=
  ∃ a b c d, am_mul Q e o t t a ∧ am_mul Q e o s s b ∧
    IntrinsicSum Q a b c ∧ IntrinsicSum Q n n d ∧ IntrinsicSum Q d d c

theorem hs_trace_norm_unique (w : rw_marked Q e o f M D P)
    (h : hs_trace_norm Q e o t s n) (g : hs_trace_norm Q e o t s m) : SameRow Q n m := by
  obtain ⟨a,b,c,d,tt,ss,ab,nn,dd⟩ := h
  obtain ⟨x,y,z,r,tx,sy,xy,mm,rr⟩ := g
  have ax := am_congr w tt tx am_refl am_refl
  have by' := am_congr w ss sy am_refl am_refl
  exact ri_half_unique w nn mm (ri_half_unique w dd rr
    ((an_group w).single ((ag_rows w ax by' am_refl).mp ab) xy))

theorem hs_trace_square (w : rw_marked Q e o f M D P)
    (qp : am_star Q e o q p) (qn : am_mul Q e o q p n)
    (qt : hs_trace Q e o q t) (qq : am_mul Q e o q q x)
    (xk : hs_trace Q e o x k) (nn : IntrinsicSum Q n n d)
    (tt : am_mul Q e o t t a) : IntrinsicSum Q d k a := by
  obtain ⟨p',star,sum⟩ := qt
  have rq := am_star_axis w qp
  have rn := am_closed w qn (am_star_axis w (am_star_rev w qp))
  obtain ⟨u,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  have nu := aq_comm w ((ri_double w ee).mpr nn) rn
  have qp' := am_move w qn am_refl (am_star_congr w qp star am_refl) am_refl
  exact hs_trace_step w star sum qp' (am_one_right w rq) qq
    ⟨e,am_star_one,ee⟩ ⟨p',star,sum⟩ xk nu tt

theorem hs_opposite_traces (w : rw_marked Q e o f M D P)
    (xy : IntrinsicSum Q x y o) (xk : hs_trace Q e o x k) (yl : hs_trace Q e o y l) :
    IntrinsicSum Q k l o := by
  obtain ⟨a,xa,xs⟩ := xk
  obtain ⟨b,yb,ys⟩ := yl
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  have co := am_star_congr w (ap_star_add w xa yb xy ab) am_star_zero am_refl
  exact raq_medial w xy ((ag_rows w am_refl am_refl co).mp ab) xs ys
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1

/-- The two squared traces add to four times q q*. The traces
    of the squares of q and i q cancel by the opposite relation. -/
theorem hs_trace_norm_of (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e)
    (qp : am_star Q e o q p) (qn : am_mul Q e o q p n)
    (iq : am_mul Q e o i q r) (qt : hs_trace Q e o q t) (rs : hs_trace Q e o r s) :
    hs_trace_norm Q e o t s n := by
  have rq := am_star_axis w qp
  have rr := am_closed w iq rq
  obtain ⟨v,jp,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) p
  have rv := ac_star_product w ij qp iq jp
  have rn := aq_quad w unit qn iq jp am_one_left
  obtain ⟨x,qq,_⟩ := am_total w rq q
  obtain ⟨y,xy,_⟩ := (an_group w).inverse x
  have square := aq_quad w ii qq iq iq ((an_left w en).mpr xy)
  obtain ⟨k,xk⟩ := hs_trace_total w (am_closed w qq rq)
  obtain ⟨l,yl⟩ := hs_trace_total w (am_closed w square rr)
  obtain ⟨a,tt,_⟩ := am_total w (am_star_axis w (hs_trace_axis w qt).2) t
  obtain ⟨b,ss,_⟩ := am_total w (am_star_axis w (hs_trace_axis w rs).2) s
  obtain ⟨d,nn⟩ := (an_group w).reversible.toProbeSum.total n n
  obtain ⟨c,dd⟩ := (an_group w).reversible.toProbeSum.total d d
  have dk := hs_trace_square w qp qn qt qq xk nn tt
  have dl := hs_trace_square w rv rn rs square yl nn ss
  exact ⟨a,b,c,d,tt,ss,raq_medial w dd (hs_opposite_traces w xy xk yl) dk dl
    ((an_group w).reversible.toProbeSum.zero (ra_origin w) c).2,nn,dd⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Polarization with three diagonal evaluations. The two input
    vectors are (a,x) and (b,y). Their sum is (c,z). -/
def hs_contrast (Q : X → X → Prop) (e o a x b y t : X) :=
  ∃ c z i j k d, IntrinsicSum Q a b c ∧ IntrinsicSum Q x y z ∧
    hs_pair Q e o true a x a x i ∧ hs_pair Q e o true b y b y j ∧
    hs_pair Q e o true c z c z k ∧ IntrinsicSum Q i j d ∧ IntrinsicSum Q d t k

theorem hs_diagonal_sum (w : rw_marked Q e o f M D P)
    (aa : hs_pair Q e o true a x a x i) (bb : hs_pair Q e o true b y b y j)
    (h : hs_pair Q e o true a x b y q) (g : hs_pair Q e o true b y a x p)
    (ab : IntrinsicSum Q a b c) (xy : IntrinsicSum Q x y z)
    (ij : IntrinsicSum Q i j d) (qp : IntrinsicSum Q q p t) (dt : IntrinsicSum Q d t k) :
    hs_pair Q e o true c z c z k := by
  obtain ⟨u,ip⟩ := (an_group w).reversible.toProbeSum.total i p
  obtain ⟨v,jq⟩ := (an_group w).reversible.toProbeSum.total j q
  have ca := hs_add w aa g ab xy ip
  have cb := hs_add w h bb ab xy (an_swap w jq)
  have uv := raq_medial w ij (an_swap w qp) ip jq dt
  exact hs_add_right w (sign := true) (T := (c,z)) (U := (a,x)) (V := (b,y))
    (W := (c,z)) ca cb ab xy uv

theorem hs_contrast_iff (w : rw_marked Q e o f M D P)
    (h : hs_pair Q e o true a x b y q) :
    hs_contrast Q e o a x b y t ↔ hs_trace Q e o q t := by
  obtain ⟨ra,rb⟩ := hs_args w h
  constructor
  · rintro ⟨c,z,i,j,k,d,ab,xy,aa,bb,cc,ij,dt⟩
    obtain ⟨p,g⟩ := hs_total w true rb ra y x
    obtain ⟨s,qp⟩ := (an_group w).reversible.toProbeSum.total q p
    obtain ⟨l,ds⟩ := (an_group w).reversible.toProbeSum.total d s
    have gg := hs_diagonal_sum w aa bb h g ab xy ij qp ds
    have st := (an_group w).cancel ds dt (hs_unique w gg cc)
    exact ⟨p,hs_adjoint w h g,(ag_rows w am_refl am_refl st).mp qp⟩
  rintro ⟨p,star,qp⟩
  obtain ⟨c,ab⟩ := (an_group w).reversible.toProbeSum.total a b
  obtain ⟨z,xy⟩ := (an_group w).reversible.toProbeSum.total x y
  obtain ⟨i,aa⟩ := hs_total w true ra ra x x
  obtain ⟨j,bb⟩ := hs_total w true rb rb y y
  obtain ⟨d,ij⟩ := (an_group w).reversible.toProbeSum.total i j
  obtain ⟨k,dt⟩ := (an_group w).reversible.toProbeSum.total d t
  exact ⟨c,z,i,j,k,d,ab,xy,aa,bb,hs_diagonal_sum w aa bb h (hs_swap w h star)
    ab xy ij qp dt,ij,dt⟩

/-- The original and rotated diagonal contrasts, together with the
    common squared norm inferred from them. -/
def hs_diagonal_data (Q : X → X → Prop) (e o i x y t s n : X) :=
  hs_contrast Q e o e x e y t ∧
    (∃ v, am_mul Q e o i x v ∧ hs_contrast Q e o i v e y s) ∧
    hs_trace_norm Q e o t s n

theorem hs_diagonal_data_iff (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e)
    (h : hs_pair Q e o true e x e y q) (qp : am_star Q e o q p)
    (iq : am_mul Q e o i q r) :
    hs_diagonal_data Q e o i x y t s n ↔
      hs_trace Q e o q t ∧ hs_trace Q e o r s ∧ am_mul Q e o q p n := by
  have ri := ad_axis w ii
  have ie := am_one_right w ri
  constructor
  · rintro ⟨a,⟨v,iv,b⟩,g⟩
    have qt := (hs_contrast_iff w h).mp a
    have rs := (hs_contrast_iff w (hs_first w h ie iv iq)).mp b
    obtain ⟨l,ql,_⟩ := am_total w (hs_axis w h) p
    have ln := hs_trace_norm_unique w (hs_trace_norm_of w en ii ij unit qp ql iq qt rs) g
    exact ⟨qt,rs,am_move w ql am_refl am_refl ln⟩
  rintro ⟨qt,rs,qn⟩
  obtain ⟨v,iv,_⟩ := am_total w ri x
  exact ⟨(hs_contrast_iff w h).mpr qt,⟨v,iv,(hs_contrast_iff w (hs_first w h ie iv iq)).mpr rs⟩,
    hs_trace_norm_of w en ii ij unit qp qn iq qt rs⟩

theorem hs_diagonal_data_total (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e) (x y : X) :
    ∃ t s n, hs_diagonal_data Q e o i x y t s n := by
  obtain ⟨q,h⟩ := hs_total w true am_unit am_unit x y
  obtain ⟨p,_,qp,_⟩ := am_star_total w (hs_axis w h)
  obtain ⟨n,qn,_⟩ := am_total w (hs_axis w h) p
  obtain ⟨r,iq,_⟩ := am_total w (ad_axis w ii) q
  obtain ⟨t,qt⟩ := hs_trace_total w (hs_axis w h)
  obtain ⟨s,rs⟩ := hs_trace_total w (am_closed w iq (hs_axis w h))
  exact ⟨t,s,n,(hs_diagonal_data_iff w en ii ij unit h qp iq).mpr ⟨qt,rs,qn⟩⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}
variable {I J : X → Prop}

/-- Start on all names with the traces of the unit and the input.
    Each strict contact cut advances one pair of scalar readings.
    Only their sum and product data occur in the update. -/
def hs_trace_run (Q : X → X → Prop) (e o t n : X) (I : X → Prop) (d u v : X) :=
  ∀ W : (X → Prop) → X → X → X → Prop,
    (∀ a b, SameRow Q a o → IntrinsicSum Q e e b → W (fun _ => True) a b t) →
    (∀ A B a b i j k x y, W A a i j → rd_cut Q A B → IntrinsicSum Q a e b →
      am_mul Q e o n i x → am_mul Q e o t j y → IntrinsicSum Q x k y → W B b j k) →
    W I d u v

/-- A local cut can empty the remaining names early. Count only
    lengths for which no branch permits another strict cut. -/
def hs_cut_trace (Q : X → X → Prop) (e o t n u : X) :=
  ∃ I d a b, rd_terminal Q e o d ∧ hs_trace_run Q e o t n I d a b ∧ SameRow Q a u

theorem hs_run_power (w : rw_marked Q e o f M D P)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n)
    (h : hs_trace_run Q e o t n I d u v) :
    ∃ a b, rpow_at Q e o q d a ∧ am_mul Q e o q a b ∧
      hs_trace Q e o a u ∧ hs_trace Q e o b v := by
  have rq := am_star_axis w qp
  refine h (fun _ c i j => ∃ a b, rpow_at Q e o q c a ∧ am_mul Q e o q a b ∧
    hs_trace Q e o a i ∧ hs_trace Q e o b j) ?_ ?_
  · intro a b ao ee
    exact ⟨e,q,rpow_null rq ao am_refl,am_one_right w rq,⟨e,am_star_one,ee⟩,⟨p,qp,qt⟩⟩
  rintro A B a b i j k x y ⟨r,s,ar,qr,ri,sj⟩ _ ab ni tj xk
  obtain ⟨c,qs,_⟩ := am_total w rq s
  obtain ⟨l,cl⟩ := hs_trace_total w (am_closed w qs (hs_trace_axis w sj).1)
  have xl := hs_trace_step w qp qt qn qr qs ri sj cl ni tj
  exact ⟨s,c,rpow_succ ar ab qr,qs,sj,
    hs_trace_move w cl am_refl ((an_group w).cancel xl xk am_refl)⟩

/-- No choices of new names or arithmetic operations are required
    as data. A run exists for every attained depth. -/
theorem hs_run_exists (w : rw_marked Q e o f M D P)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n)
    (h : rd_depth Q e o I d) : ∃ u v, hs_trace_run Q e o t n I d u v := by
  have rq := am_star_axis w qp
  have rp := am_star_axis w (am_star_rev w qp)
  refine h (fun A a => ∃ i j, hs_trace_run Q e o t n A a i j) ?_ ?_
  · intro a ao
    obtain ⟨b,ee⟩ := (an_group w).reversible.toProbeSum.total e e
    exact ⟨b,t,fun _ start _ => start a b ao ee⟩
  rintro A B a b ⟨i,j,run⟩ cut ab
  obtain ⟨r,s,_,qr,ri,sj⟩ := hs_run_power w qp qt qn run
  obtain ⟨c,qs,_⟩ := am_total w rq s
  obtain ⟨k,ck⟩ := hs_trace_total w (am_closed w qs (hs_trace_axis w sj).1)
  obtain ⟨x,ni,_⟩ := am_total w (am_closed w qn rp) i
  obtain ⟨y,tj,_⟩ := am_total w (an_sum_axis w rq rp qt) j
  have xk := hs_trace_step w qp qt qn qr qs ri sj ck ni tj
  exact ⟨j,k,fun W start step => step A B a b i j k x y (run W start step) cut ab ni tj xk⟩

/-- The stopping test picks out the cube without naming a power
    in the definition of the run. -/
theorem hs_cut_trace_iff (w : rw_marked Q e o f M D P)
    (qp : am_star Q e o q p) (qt : IntrinsicSum Q q p t) (qn : am_mul Q e o q p n)
    (cube : hs_cube Q e o q r) :
    hs_cut_trace Q e o t n u ↔ hs_trace Q e o r u := by
  obtain ⟨a,ee⟩ := (an_group w).reversible.toProbeSum.total e e
  obtain ⟨b,ae⟩ := (an_group w).reversible.toProbeSum.total a e
  obtain ⟨c,qq,qc⟩ := cube
  have target := rpow_succ (rpow_succ (rpow_one w (am_star_axis w qp)) ee qq) ae qc
  constructor
  · rintro ⟨A,d,i,j,done,run,iu⟩
    obtain ⟨s,_,pwr,_,su,_⟩ := hs_run_power w qp qt qn run
    have db := (rd_terminal_iff w ee ae).mp done
    exact hs_trace_move w su (rpow_congr w pwr target am_refl db) iu
  intro ru
  have done : rd_terminal Q e o b := (rd_terminal_iff w ee ae).mpr am_refl
  obtain ⟨A,depth⟩ := done.1
  obtain ⟨i,j,run⟩ := hs_run_exists w qp qt qn depth
  obtain ⟨s,_,pwr,_,si,_⟩ := hs_run_power w qp qt qn run
  have iu := hs_trace_unique w si ru (rpow_unique w pwr target)
  exact ⟨A,b,i,j,done,run,iu⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Read a candidate with two runs on self-adjoint rows. Both runs
    use the same norm and stop at a globally terminal depth. -/
def hs_diagonal_read (Q : X → X → Prop) (e o i j x y z : X) :=
  ∃ t s n u v b, hs_diagonal_data Q e o i x y t s n ∧
    hs_cut_trace Q e o t n u ∧ hs_cut_trace Q e o s n v ∧
    hs_trace Q e o z u ∧ am_mul Q e o j z b ∧ hs_trace Q e o b v

/-- For any name of the compact output, the two runs test the traces
    of that output and its rotation by the opposite turn. -/
theorem hs_output_traces (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e)
    (data : hs_diagonal_data Q e o i x y t s n)
    (h : ac_compact Q e o x y z) (jz : am_mul Q e o j z b) :
    (hs_cut_trace Q e o t n u ↔ hs_trace Q e o z u) ∧
    (hs_cut_trace Q e o s n v ↔ hs_trace Q e o b v) := by
  obtain ⟨q,xy,cube⟩ := (hs_compact w).mp h
  obtain ⟨p,_,qp,_⟩ := am_star_total w (hs_axis w xy)
  obtain ⟨r,iq,_⟩ := am_total w (ad_axis w ii) q
  obtain ⟨⟨p',qp',qt⟩,⟨a,ra,rs⟩,qn⟩ :=
    (hs_diagonal_data_iff w en ii ij unit xy qp iq).mp data
  have rn := am_move w qn am_refl (am_star_congr w qp qp' am_refl) am_refl
  obtain ⟨l,jp,_⟩ := am_total w (am_star_axis w (am_star_rev w ij)) p
  have rl := ac_star_product w ij qp iq jp
  have ra' := am_move w (aq_quad w unit qn iq jp am_one_left)
    am_refl (am_star_congr w rl ra am_refl) am_refl
  have im := (an_right w en (ad_axis w ii)).mpr (an_skew w en ii ij)
  exact ⟨hs_cut_trace_iff w qp' qt rn cube,
    hs_cut_trace_iff w ra rs ra' (hs_cube_product w ⟨m,ii,im⟩ cube iq jz)⟩

/-- The candidate need not have the right symmetries, contacts,
    fibre partition, orientation or even a preassigned scalar type. -/
theorem hs_diagonal_read_iff (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m)
    (ij : am_star Q e o i j) (unit : am_mul Q e o i j e)
    (ne : ¬ SameRow Q i j) :
    hs_diagonal_read Q e o i j x y z ↔ ac_compact Q e o x y z := by
  have rj := am_star_axis w (am_star_rev w ij)
  constructor
  · rintro ⟨t,s,n,u,v,b,data,tu,sv,zu,jz,bv⟩
    obtain ⟨a,k,_⟩ := (ac_total w x y).1
    obtain ⟨d,ja,_⟩ := am_total w rj a
    obtain ⟨ua,vd⟩ := hs_output_traces w en ii ij unit (u := u) (v := v) data k ja
    have az := hs_trace_separates w (am_star_rev w ij) (fun h => ne (am_rev h))
      (ua.mp tu) zu ja jz (vd.mp sv) bv
    exact (ac_move w am_refl am_refl az).1 k
  intro k
  obtain ⟨t,s,n,data⟩ := hs_diagonal_data_total w en ii ij unit x y
  have rz : Aligned Q e z := by
    obtain ⟨_,_,_,_,_,dd,dz⟩ := k
    exact am_closed w dz (am_closed w dd (ad_axis w dz))
  obtain ⟨b,jz,_⟩ := am_total w rj z
  obtain ⟨u,zu⟩ := hs_trace_total w rz
  obtain ⟨v,bv⟩ := hs_trace_total w (am_closed w jz rz)
  obtain ⟨ua,vd⟩ := hs_output_traces w en ii ij unit (u := u) (v := v) data k jz
  exact ⟨t,s,n,u,v,b,data,ua.mpr zu,vd.mpr bv,zu,jz,bv⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- If (1+a)(1+b) = 4 and ab + j = 1, then
    (1-a)(1-b) + (j+j) = 0. All endpoints are specified on rows. -/
theorem hs_four_gap (w : rw_marked Q e o f M D P)
    (ea : IntrinsicSum Q e a u) (eb : IntrinsicSum Q e b v)
    (two : IntrinsicSum Q e e t) (tt : am_mul Q e o t t r) (uv : am_mul Q e o u v r)
    (ab : am_mul Q e o a b p) (pj : IntrinsicSum Q p j e)
    (ma : IntrinsicSum Q m a e) (bn : IntrinsicSum Q b n e)
    (mn : am_mul Q e o m n k) (jj : IntrinsicSum Q j j l) : IntrinsicSum Q k l o := by
  have g := an_group w
  have ra := ad_axis w ab
  obtain ⟨q,an',_⟩ := am_total w ra n
  obtain ⟨d,av,_⟩ := am_total w ra v
  have ap := ag_distrib w eb (am_one_right w ra) ab av
  have vd := ad_right w g ea am_one_left av uv
  have pq := ag_distrib w bn ab an' (am_one_right w ra)
  have qk := ad_right w g (an_swap w ma) an' mn am_one_left
  have vn := an_swap w (az_rotate w (an_swap w bn) (an_swap w eb) two)
  have tn := az_difference w ((ri_double w two).mp tt) vd vn
  obtain ⟨s,pp⟩ := g.reversible.toProbeSum.total p p
  obtain ⟨f',kt⟩ := g.reversible.toProbeSum.total k t
  have qs := az_rotate w (an_swap w pq) pp ap
  have qf := az_rotate w qk kt (an_swap w tn)
  have fs := g.cancel qf qs am_refl
  have sl := raq_medial w pj pj pp jj two
  have tk := (ag_rows w am_refl am_refl fs).mp (an_swap w kt)
  obtain ⟨z,kl⟩ := g.reversible.toProbeSum.total k l
  have zo := g.cancel (az_rotate w tk kl sl) (g.reversible.toProbeSum.zero g.origin t).2 am_refl
  exact (ag_rows w am_refl am_refl zo).mp kl

/-- A shared direct reading at pairing one forces that pairing at the
    target if the two target diagonal values have product one. The two
    terms of the gap are a norm and twice the Gram determinant. -/
theorem hs_unit_saturation (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x i) (yy : ap_value Q e o y y j)
    (ij : am_mul Q e o i j e)
    (root : ac_shift Q e o e r) (cell : ac_compact Q e o x y r) :
    ap_value Q e o x y e := by
  obtain ⟨a,xy,u,_,ea,uu,ur⟩ := cell
  obtain ⟨t,_,two,sq,ts⟩ := root
  obtain ⟨b,yx,_⟩ := ap_total w y x
  have star := aq_star w xy yx
  obtain ⟨v,eb⟩ := (an_group w).reversible.toProbeSum.total e b
  have uv := ap_star_add w am_star_one star ea eb
  have fixed := ap_star_add w am_star_one am_star_one two two
  have prod := hs_cube_modulus w fixed uv ⟨_,sq,ts⟩ ⟨_,uu,ur⟩ sq
  obtain ⟨p,ab,_⟩ := am_total w xy.1 b
  obtain ⟨d,sd,pd⟩ := (rm_cauchy w xx yy xy yx ij ab).1
  have g := an_group w
  obtain ⟨m,am'⟩ := g.reversible.onto a e
  obtain ⟨n,bn⟩ := g.reversible.onto b e
  have rm := az_diff_axis w xy.1 am_unit am'
  obtain ⟨k,mn,_⟩ := am_total w rm n
  obtain ⟨l,dd⟩ := g.reversible.toProbeSum.total d d
  obtain ⟨h,_,mh,_⟩ := am_star_total w rm
  obtain ⟨c,bc⟩ := g.reversible.toProbeSum.total b h
  have ec := am_star_congr w (ap_star_add w star mh am' bc) am_star_one am_refl
  have sn := am_star_move w mh am_refl (g.cancel bc bn ec)
  have gap := hs_four_gap w ea eb two sq prod ab pd (an_swap w am') bn mn dd
  have ko := (ro_proper w (rr_norm w sn mn) (ro_add w sd sd dd) gap).1
  have mo := ((am_zero w mn).mp ko).elim id (aq_star_zero w sn).mp
  have ae := g.single (g.reversible.toProbeSum.zero g.origin a).2 ((ag_rows w am_refl mo am_refl).mp am')
  exact ap_compat w xy am_refl am_refl ae

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- A point y paired to x at one has the minimum possible norm when
    its squared norm is inverse to that of x. Such a y always exists. -/
theorem hs_normal_probe (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (na : ¬ SameRow Q a o) :
    ∃ y b, ap_value Q e o x y e ∧ ap_value Q e o y y b ∧ am_mul Q e o a b e := by
  obtain ⟨b,rb,_,_,ab,ba,_⟩ := am_inverse w xx.1 na
  obtain ⟨y,bx,_⟩ := am_total w rb x
  have xy := aq_second w xx (ro_inv_fixed w (aq_star w xx xx) ab rb) bx ba
  exact ⟨y,b,xy,ap_linear w xy bx (am_one_right w rb),ab⟩

/-- At equality with pairing one, the first row is a prescribed
    multiple of the second. No comparison against an outside frame. -/
theorem hs_probe_multiple (w : rw_marked Q e o f M D P)
    (xx : ap_value Q e o x x a) (yy : ap_value Q e o y y b)
    (ab : am_mul Q e o a b e) (xy : ap_value Q e o x y e)
    (ay : am_mul Q e o a y z) : SameRow Q x z := by
  have sa := aq_star w xx xx
  have ae := am_one_right w xx.1
  have xz := aq_second w xy sa ay ae
  have zy := ap_linear w yy ay ab
  exact hs_probe_identify w xx (ap_swap w xz sa) xz (aq_second w zy sa ay ae)

/-- Recover the opposite of an image by comparing two cells against
    the same column. One base is the double unit and the other is zero. -/
theorem hs_probe_opposite (w : rw_marked Q e o f M D P)
    (xn : IntrinsicSum Q x n o) (xy : ap_value Q e o x y e)
    (uu : ap_value Q e o u u a) (vv : ap_value Q e o v v a)
    (pp : ap_value Q e o p p b) (ab : am_mul Q e o a b e)
    (hit : ∃ r, ac_compact Q e o x y r ∧ ac_compact Q e o u p r)
    (other : ∃ s, ac_compact Q e o n y s ∧ ac_compact Q e o v p s) :
    IntrinsicSum Q u v o := by
  obtain ⟨_,⟨_,h,g⟩,c⟩ := hit
  have up := hs_unit_saturation w uu pp ab (hs_shift_move w g (ap_unique w h xy) am_refl) c
  obtain ⟨s,⟨i,ny,si⟩,j,vp,sj⟩ := other
  obtain ⟨k,ek,_⟩ := (an_group w).inverse e
  have ei := (ag_rows w am_refl (ap_unique w (hs_negate_pair w xn ek xy) ny) am_refl).mp ek
  have ej := (ac_shift_zero w sj).mp ((ac_shift_zero w si).mpr ei)
  obtain ⟨t,vt,_⟩ := (an_group w).inverse v
  have tp := hs_negate_pair w vt (an_swap w ej) vp
  obtain ⟨_,ap',_⟩ := am_total w uu.1 p
  have uz := hs_probe_multiple w uu pp ab up ap'
  have tz := hs_probe_multiple w (hs_two_negatives w vt vt vv) pp ab tp ap'
  exact (ag_rows w (am_trans uz (am_rev tz)) am_refl am_refl).mpr (an_swap w vt)

/-- Totality supplies the one auxiliary column. The relation need
    not be assumed onto, single-valued, or compatible with sums. -/
theorem hs_single_opposite (w : rw_marked Q e o f M D P)
    (face : (∀ x y z, K x y z ↔ ac_compact Q e o x y z) ∨
      (∀ x y z, K x y z ↔ ac_partner Q e o x y z))
    (all : ∀ x, ∃ u, R x u)
    (hits : ∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z)
    (xn : IntrinsicSum Q x n o) (xu : R x u) (nv : R n v) : IntrinsicSum Q u v o := by
  obtain ⟨a,xx,_⟩ := ap_total w x x
  have uu := hs_single_diagonal w face (hits xu xu) xx
  have vv := hs_single_diagonal w face (hits nv nv) (hs_two_negatives w xn xn xx)
  rcases ro_cases w a with ao|na
  · have uo := (ah_anisotropic w uu).mp ao
    have vo := (ah_anisotropic w vv).mp ao
    exact (ag_rows w uo vo am_refl).mpr ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1
  obtain ⟨y,b,xy,yy,ab⟩ := hs_normal_probe w xx na
  obtain ⟨p,pp,read⟩ := hs_single_column w face all hits yy
  exact hs_probe_opposite w xn xy uu vv pp ab (read xu) (read nv)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- A shared direct output at opposite rows is equivalent to a
    shared inverse output at the original rows, even at a pole. -/
theorem hs_shared_inverse (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (xn : IntrinsicSum Q x n o) (up : IntrinsicSum Q u p o) :
    (∃ t, K n y t ∧ K p v t) ↔ ∃ z, L x y z ∧ L u v z := by
  constructor
  · rintro ⟨t,h,g⟩
    have k := (first n y t).mp h
    have axis : Aligned Q e t := by
      obtain ⟨a,ny,s⟩ := k
      obtain ⟨_,r,ar⟩ := ac_shift_total w ny.1
      exact am_along ar (ac_shift_unique w r s am_refl)
    obtain ⟨z,tz⟩ := ac_recip_total w axis
    exact ⟨z,(second x y z).mpr ((hs_opposite_cells w xn).mpr ⟨t,k,tz⟩),
      (second u v z).mpr ((hs_opposite_cells w up).mpr ⟨t,(first p v t).mp g,tz⟩)⟩
  rintro ⟨z,h,g⟩
  obtain ⟨t,k,tz⟩ := (hs_opposite_cells w xn).mp ((second x y z).mp h)
  obtain ⟨_,l,sz⟩ := (hs_opposite_cells w up).mp ((second u v z).mp g)
  have st := ac_recip_unique w (hs_inverse_flip w sz) (hs_inverse_flip w tz) am_refl
  exact ⟨t,(first n y t).mpr k,(first p v t).mpr ((ac_move w am_refl am_refl st).1 l)⟩

/-- A total action with a common output on either one of the two
    tables automatically has common outputs on both. -/
theorem hs_both_from_one (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : (∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z) ∨
      (∀ {x y u v}, R x u → R y v → ∃ z, L x y z ∧ L u v z)) :
    ∀ {x y u v}, R x u → R y v → hs_match K L x y u v := by
  intro x y u v xu yv
  obtain ⟨n,xn,_⟩ := (an_group w).inverse x
  obtain ⟨p,np⟩ := all n
  rcases hits with k|l
  · have up := hs_single_opposite w (.inl first) all k xn xu np
    exact ⟨k xu yv,(hs_shared_inverse w first second xn up).mp (k np yv)⟩
  have up := hs_single_opposite w (.inr second) all l xn xu np
  exact ⟨(hs_shared_inverse w first second (an_swap w xn) (an_swap w up)).mpr (l np yv),l xu yv⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

theorem hs_face_edges (face : hs_face K) : Equivalent (KernelEdges K) (Links K) := by
  obtain ⟨e,o,f,M,D,P,Z,w,p,h⟩ := hs_single_channel.mp face
  obtain ⟨r,rr,move⟩ := hs_response_scale w p
  have re := (hs_scale_exact w p move h rr).mp (fun _ _ => Iff.rfl)
  have nz : ¬ SameRow (Links K) r o := fun ro => am_one_live w (am_trans (am_rev re) ro)
  intro x y
  have rx : am_mul (Links K) e o r x x := am_move w am_one_left (am_rev re) am_refl am_refl
  exact (hs_scaled_edge w p move h rx).trans ⟨fun a => a.resolve_left nz,Or.inr⟩

theorem hs_face_cells (face : hs_face K) : KeepsLabels K (SameRow (Links K)) := by
  intro x y u v xu yv z
  obtain ⟨e,s|s⟩ := hs_face_runs.mp face
  · obtain ⟨o,f,M,D,P,w,k,_⟩ := au_criterion.mp (rax_solution_iff.mp s)
    exact (k x y z).trans (Iff.trans
      ⟨(ac_move w xu yv am_refl).1,(ac_move w (am_rev xu) (am_rev yv) am_refl).1⟩ (k u v z).symm)
  obtain ⟨o,f,M,D,P,w,_,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  exact (l x y z).trans (Iff.trans
    ⟨(ac_move w xu yv am_refl).2,(ac_move w (am_rev xu) (am_rev yv) am_refl).2⟩ (l u v z).symm)

/-- A total relation need only exhibit one common output per cell. -/
def hs_isometry (K : X → X → X → Prop) (R : X → X → Prop) :=
  (∀ x, ∃ u, R x u) ∧ (∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z)

theorem hs_isometry_of (face : hs_face K) (a : TableAction K R) : hs_isometry K R := by
  obtain ⟨e,o,f,M,D,P,Z,w,p,h⟩ := hs_single_channel.mp face
  refine ⟨a.total,?_⟩
  intro x y u v xu yv
  obtain ⟨z,t⟩ := hs_either_total w p (hs_forget_direction h) x y
  exact ⟨z,t,(a.compares xu yv z).mp t⟩

theorem hs_joint_action (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (all : ∀ x, ∃ u, R x u)
    (hits : (∀ {x y u v}, R x u → R y v → ∃ z, K x y z ∧ K u v z) ∨
      (∀ {x y u v}, R x u → R y v → ∃ z, L x y z ∧ L u v z)) :
    (∀ u, ∃ x v, R x v ∧ SameRow Q v u) ∧
    (∀ x y u v, R x u → R y v → (SameRow Q x y ↔ SameRow Q u v)) ∧
    KeepsLabels K R ∧ KeepsLabels L R := by
  have both : ∀ {x y u v}, R x u → R y v → hs_match K L x y u v :=
    hs_both_from_one w first second all hits
  have law := (hs_table_iff w first second all).mp both
  obtain ⟨cover,rows,_⟩ := hs_plane_rigid w all am_refl ((hs_table_rigid w first second all).1 both)
  have cells : ∀ {x y u v}, R x u → R y v →
      (∀ z, K x y z ↔ K u v z) ∧ (∀ z, L x y z ↔ L u v z) := by
    intro x y u v xu yv
    have au : hs_extend Q e (SameRow Q) R (e,x) (e,u) := ⟨am_unit,am_refl,xu⟩
    have bv : hs_extend Q e (SameRow Q) R (e,y) (e,v) := ⟨am_unit,am_refl,yv⟩
    exact (hp_ordered_cells w first second law au bv).2
  exact ⟨cover,rows,fun a b => (cells a b).1,fun a b => (cells a b).2⟩

theorem hs_single_data (face : hs_face K) (h : hs_isometry K R) :
    (∀ u, ∃ x v, R x v ∧ SameRow (Links K) v u) ∧
    (∀ x y u v, R x u → R y v → (SameRow (Links K) x y ↔ SameRow (Links K) u v)) ∧
    KeepsLabels K R := by
  obtain ⟨e,s|s⟩ := hs_face_runs.mp face
  · obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
    obtain ⟨a,b,c,_⟩ := hs_joint_action w k l h.1 (.inl h.2)
    exact ⟨a,b,c⟩
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp s)
  obtain ⟨a,b,_,c⟩ := hs_joint_action w k l h.1 (.inr h.2)
  exact ⟨a,b,c⟩

/-- Include every representative of each output row. Coverage,
    invariance under input representatives and all labels follow. -/
theorem hs_complete_action (face : hs_face K) (h : hs_isometry K R) :
    TableAction K (Chain R (SameRow (Links K))) := by
  obtain ⟨cover,rows,labels⟩ := hs_single_data face h
  have d := hs_face_edges face
  constructor
  · intro x
    obtain ⟨u,xu⟩ := h.1 x
    exact ⟨u,u,xu,am_refl⟩
  · exact cover
  · rintro x y u v xu yv ⟨p,xp,py⟩
    obtain ⟨q,uq⟩ := h.1 u
    have pq := (rows x u p q xp uq).mp ((d.row x u).mp xu)
    exact ⟨q,uq,am_trans (am_rev pq) (am_trans py ((d.row y v).mp yv))⟩
  rintro x y u v ⟨p,xp,pu⟩ ⟨q,yq,qv⟩ z
  exact (labels xp yq z).trans (hs_face_cells face pu qv z)

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The two incidence relations differ. They give exactly the same
    test for when two names represent a point. -/
theorem hs_face_rows (sol : rax_solution Q e K L) (x y : X) :
    SameRow (KernelEdges K) x y ↔ SameRow (KernelEdges L) x y := by
  obtain ⟨a,b⟩ := hs_both_inputs sol
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp a)
  obtain ⟨_,_,_,_,_,g,m,n⟩ := au_criterion.mp (rax_solution_iff.mp b)
  obtain ⟨_,_,_,_,_,_,rows,_⟩ := hs_comparison_unique w k l g m n
  obtain ⟨h,t⟩ := hs_face_of sol
  exact ((hs_face_edges h).row x y).trans ((rows x y).trans ((hs_face_edges t).row x y).symm)

theorem hs_same_group (sol : rax_solution Q e K L) (R : X → X → Prop) :
    (hs_isometry K R ↔ hs_isometry L R) ∧ (TableAction K R ↔ TableAction L R) := by
  obtain ⟨_,_,_,_,_,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  obtain ⟨p,q⟩ := hs_face_of sol
  have forward (h : hs_isometry K R) : hs_isometry L R :=
    ⟨h.1,fun a b => (hs_both_from_one w k l h.1 (.inl h.2) a b).2⟩
  have back (h : hs_isometry L R) : hs_isometry K R :=
    ⟨h.1,fun a b => (hs_both_from_one w k l h.1 (.inr h.2) a b).1⟩
  refine ⟨⟨forward,back⟩,⟨?_,?_⟩⟩
  · intro h
    exact ⟨h.total,h.onto,fun a b =>
      h.respects ((hs_face_rows sol _ _).mpr a) ((hs_face_rows sol _ _).mpr b),
      (hs_single_data q (forward (hs_isometry_of p h))).2.2⟩
  intro h
  exact ⟨h.total,h.onto,fun a b =>
    h.respects ((hs_face_rows sol _ _).mp a) ((hs_face_rows sol _ _).mp b),
    (hs_single_data p (back (hs_isometry_of q h))).2.2⟩

theorem hs_action_reverse (a : TableAction K R) : TableAction K (Reverse R) :=
  ⟨a.onto,a.total,fun h g t => a.respects g h t,fun h g z => (a.compares h g z).symm⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The identity of the point group is agreement of rows in any
    presentation of the pair. -/
theorem hs_point_rows (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    (SameRow Q x y ↔ SameRow (Links K) x y) ∧
    (SameRow Q x y ↔ SameRow (KernelEdges K) x y) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  obtain ⟨_,_,_,_,_,g,k,l⟩ := au_criterion.mp (rax_solution_iff.mp (hs_both_inputs sol).1)
  obtain ⟨_,_,_,_,_,_,rows,_⟩ := hs_comparison_unique w first second g k l
  exact ⟨rows x y,(rows x y).trans (((hs_face_edges (hs_face_of sol).1).row x y).symm)⟩

/-- It suffices to exhibit a total relation preserving pairing values
    and containing all names of its outputs. Coverage follows. -/
theorem hs_pair_to_action (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (total : ∀ x, ∃ y, R x y)
    (names : ∀ {x y z}, R x y → SameRow Q y z → R x z)
    (keep : ∀ {x y u v a}, R x u → R y v → ap_value Q e o x y a → ap_value Q e o u v a) :
    TableAction K R := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have test : hs_isometry K R := by
    refine ⟨total,?_⟩
    intro x y u v xu yv
    obtain ⟨z,⟨a,xy,s⟩,_⟩ := (ac_total w x y).1
    exact ⟨z,(first x y z).mpr ⟨a,xy,s⟩,(first u v z).mpr ⟨a,keep xu yv xy,s⟩⟩
  have act := hs_complete_action (hs_face_of sol).1 test
  have lift {x y : X} (h : R x y) : Chain R (SameRow (Links K)) x y := ⟨y,h,am_refl⟩
  have drop {x y : X} (h : Chain R (SameRow (Links K)) x y) : R x y := by
    obtain ⟨z,xz,zy⟩ := h
    exact names xz ((hs_point_rows w first second z y).1.mpr zy)
  refine ⟨total,?_,fun a b t => drop (act.respects a b (lift t)),
    fun u v => act.compares (lift u) (lift v)⟩
  intro y
  obtain ⟨x,h⟩ := act.onto y
  exact ⟨x,drop h⟩

theorem hs_action_linear (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (g : TableAction K R) :
    (∀ {x y u v a}, R x u → R y v → ap_value Q e o x y a → ap_value Q e o u v a) ∧
    (∀ {x y u}, R x y → R x u → SameRow Q y u) ∧
    (∀ {x y z u v p}, R x u → R y v → R z p → IntrinsicSum Q x y z → IntrinsicSum Q u v p) ∧
    (∀ {a x y u v}, R x u → R y v → am_mul Q e o a x y → am_mul Q e o a u v) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have h := hs_isometry_of (hs_face_of sol).1 g
  have both : ∀ {x y u v}, R x u → R y v → hs_match K L x y u v :=
    hs_both_from_one w first second g.total (.inl h.2)
  obtain ⟨_,rows,add,mul⟩ := hs_plane_rigid w g.total am_refl
    ((hs_table_rigid w first second g.total).1 both)
  exact ⟨fun a b => (hs_table_pair w first second g.total both a b).mp,
    fun a b => (rows _ _ _ _ a b).mp am_refl,
    fun a b c => (add _ _ _ _ _ _ a b c).mp,
    fun a b m => (mul _ _ _ _ _ _ (ad_axis w m) am_refl a b).mp m⟩

/-- Membership in the centre of the comparison group. This is the
    first part of the existing selection test, without a period. -/
def hs_central (K : X → X → X → Prop) (R : X → X → Prop) :=
  TableAction K R ∧
    ∀ T, TableAction K T → ∀ {x y u v}, T x u → T y v → (R x y ↔ R u v)

theorem hs_central_both (sol : rax_solution Q e K L) (R : X → X → Prop) :
    hs_central K R ↔ hs_central L R := by
  constructor
  · rintro ⟨g,c⟩
    exact ⟨(hs_same_group sol R).2.mp g,fun T t => c T ((hs_same_group sol T).2.mpr t)⟩
  rintro ⟨g,c⟩
  exact ⟨(hs_same_group sol R).2.mpr g,fun T t => c T ((hs_same_group sol T).2.mp t)⟩

theorem hs_selected_both (sol : rax_solution Q e K L) (R : X → X → Prop) :
    TableSelected K R ↔ TableSelected L R := by
  constructor
  · rintro ⟨g,c,four,x,y,z,xy,yz,ne⟩
    obtain ⟨h,d⟩ := (hs_central_both sol R).mp ⟨g,c⟩
    exact ⟨h,d,fun a b t u v p q r s => (hs_face_rows sol v a).mp (four a b t u v p q r s),
      x,y,z,xy,yz,fun eq => ne ((hs_face_rows sol z x).mpr eq)⟩
  rintro ⟨g,c,four,x,y,z,xy,yz,ne⟩
  obtain ⟨h,d⟩ := (hs_central_both sol R).mpr ⟨g,c⟩
  exact ⟨h,d,fun a b t u v p q r s => (hs_face_rows sol v a).mpr (four a b t u v p q r s),
    x,y,z,xy,yz,fun eq => ne ((hs_face_rows sol z x).mp eq)⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- A split relative to any chosen direction, including the origin. -/
theorem hs_ray_split (w : rw_marked Q e o f M D P) (i x : X) :
    ∃ a p v, am_mul Q e o a i p ∧ IntrinsicSum Q p v x ∧ ap_value Q e o v i o := by
  obtain ⟨c,ii,_⟩ := ap_total w i i
  rcases ro_cases w c with co|live
  · have zi := (am_is_zero w).mpr ((ah_anisotropic w ii).mp co)
    exact ⟨o,o,x,am_zero_left,((an_group w).reversible.toProbeSum.zero (ra_origin w) x).1,ap_null w zi x⟩
  obtain ⟨d,xi,_⟩ := ap_total w x i
  obtain ⟨a,ac⟩ := ap_divide w ii.1 xi.1 live
  obtain ⟨p,ip,_⟩ := am_total w (ad_axis w ac) i
  obtain ⟨v,pv⟩ := (an_group w).reversible.onto p x
  exact ⟨a,p,v,ip,pv,hs_probe_difference w pv (ap_linear w ii ip ac) xi⟩

theorem hs_split_form (w : rw_marked Q e o f M D P)
    (ip : am_mul Q e o a i p) (iq : am_mul Q e o b i q)
    (vx : IntrinsicSum Q p v x) (uy : IntrinsicSum Q q u y)
    (vi : ap_value Q e o v i o) (ui : ap_value Q e o u i o)
    (pq : ap_value Q e o p q r) (vu : ap_value Q e o v u s)
    (rs : IntrinsicSum Q r s t) : ap_value Q e o x y t := by
  have zero := (an_group w).reversible.toProbeSum.zero (ra_origin w)
  have pu := ap_linear w (ap_swap w ui am_star_zero) ip (am_zero_right w (ad_axis w ip))
  have qv := ap_linear w (ap_swap w vi am_star_zero) iq (am_zero_right w (ad_axis w iq))
  exact ah_add_right w (ap_add w pq (ap_swap w qv am_star_zero) vx (zero r).2)
    (ap_add w pu vu vx (zero s).1) uy rs

/-- There is a comparison symmetry fixing the chosen direction,
    reversing its orthogonal complement and fixing only multiples
    of the direction. The witness uses no chosen coordinates. -/
theorem hs_group_reflection (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (i : X) :
    ∃ T, TableAction K T ∧ T i i ∧
      (∀ y, T y y → ∃ a, am_mul Q e o a i y) ∧
      (∀ y z, ap_value Q e o y i o → IntrinsicSum Q y z o → T y z) := by
  let T := fun x y => ∃ a p v u, am_mul Q e o a i p ∧ IntrinsicSum Q p v x ∧
    ap_value Q e o v i o ∧ IntrinsicSum Q v u o ∧ IntrinsicSum Q p u y
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  have total (x : X) : ∃ y, T x y := by
    obtain ⟨a,p,v,ip,pv,vi⟩ := hs_ray_split w i x
    obtain ⟨u,vu,_⟩ := g.inverse v
    obtain ⟨y,pu⟩ := g.reversible.toProbeSum.total p u
    exact ⟨y,a,p,v,u,ip,pv,vi,vu,pu⟩
  have names {x y z : X} (h : T x y) (eq : SameRow Q y z) : T x z := by
    obtain ⟨a,p,v,u,ip,pv,vi,vu,pu⟩ := h
    exact ⟨a,p,v,u,ip,pv,vi,vu,(ag_rows w am_refl am_refl eq).mp pu⟩
  have keep : ∀ {x y j k r}, T x j → T y k → ap_value Q e o x y r → ap_value Q e o j k r := by
    rintro x y j k r ⟨a,p,v,m,ip,pv,vi,vm,pm⟩ ⟨b,q,u,n,iq,qu,ui,un,qn⟩ xy
    obtain ⟨c,pq,_⟩ := ap_total w p q
    obtain ⟨d,vu,_⟩ := ap_total w v u
    obtain ⟨t,cd⟩ := g.reversible.toProbeSum.total c d
    have old := hs_split_form w ip iq pv qu vi ui pq vu cd
    have mi := hs_negate_pair w vm (zero o).1 vi
    have ni := hs_negate_pair w un (zero o).1 ui
    have new := hs_split_form w ip iq pm qn mi ni pq (hs_two_negatives w vm un vu) cd
    exact ap_compat w new am_refl am_refl (ap_unique w old xy)
  refine ⟨T,hs_pair_to_action w first second total names keep,
    ⟨e,i,o,o,am_one_left,(zero i).2,ap_zero w i,(zero o).1,(zero i).2⟩,?_,?_⟩
  · rintro y ⟨a,p,v,u,ip,pv,_,vu,pu⟩
    have vo := (an_fixed w vu).mp (g.cancel pv pu am_refl)
    have py := g.single (zero p).2 ((ag_rows w am_refl vo am_refl).mp pv)
    exact ⟨a,am_move w ip am_refl am_refl py⟩
  intro y z yi yz
  exact ⟨o,o,y,z,am_zero_left,(zero y).1,yi,yz,(zero z).1⟩

/-- A line through the origin can be tested using just the stabilizer
    of one point. At the origin this picks out only the zero row. -/
theorem hs_group_line (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    (∀ T, TableAction K T → T x x → T y y) ↔ ∃ a, am_mul Q e o a x y := by
  constructor
  · intro fixed
    obtain ⟨T,h,xx,ray,_⟩ := hs_group_reflection w first second x
    exact ray y (fixed T h xx)
  rintro ⟨a,xy⟩ T h xx
  obtain ⟨v,yv⟩ := h.total y
  have xv := (hs_action_linear w first second h).2.2.2 xx yv xy
  have vy := am_congr w xv xy am_refl am_refl
  exact h.respects am_refl ((hs_point_rows w first second v y).2.mp vy) yv

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The central action carries every point into its own line, since
    every symmetry fixing the input has to fix its image. -/
theorem hs_central_ray (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (c : hs_central K R) (xy : R x y) : ∃ a, am_mul Q e o a x y := by
  apply (hs_group_line w first second x y).mp
  intro T g xx
  obtain ⟨v,yv⟩ := g.total y
  have xv := (c.2 T g xx yv).mp xy
  have vy := (hs_action_linear w first second c.1).2.1 xv xy
  exact g.respects am_refl ((hs_point_rows w first second v y).2.mp vy) yv

/-- Compare x, the unit and their sum. For x perpendicular to the
    unit, the first coordinate identifies the scalar on the sum. -/
theorem hs_central_perp (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (c : hs_central K R) (ek : R e k) (rk : Aligned Q e k)
    (xy : R x y) (xe : ap_value Q e o x e o) : am_mul Q e o k x y := by
  have g := an_group w
  have zero := g.reversible.toProbeSum.zero g.origin
  obtain ⟨a,ax⟩ := hs_central_ray w first second c xy
  have ye := ap_linear w xe ax (am_zero_right w (ad_axis w ax))
  obtain ⟨z,ex⟩ := g.reversible.toProbeSum.total e x
  obtain ⟨v,zv⟩ := c.1.total z
  have ky := (hs_action_linear w first second c.1).2.2.1 ek xy zv ex
  obtain ⟨t,tz⟩ := hs_central_ray w first second c zv
  have ze := ap_add w (ap_scalar w am_unit) xe ex (zero e).2
  have tk := ap_unique w (ap_linear w ze tz (am_one_right w (ad_axis w tz)))
    (ap_add w (ap_scalar w rk) ye ky (zero k).2)
  obtain ⟨_,kx,_⟩ := am_total w rk x
  have ku := ag_distrib w ex (am_one_right w rk) kx (am_move w tz tk am_refl am_refl)
  exact am_move w kx am_refl am_refl (g.cancel ku ky am_refl)

/-- Determine the entire action from the image of the unit. Split an
    arbitrary input into the unit direction and its perpendicular. -/
theorem hs_central_scalar (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (c : hs_central K R) (ek : R e k) :
    Aligned Q e k ∧ ∀ x y, R x y ↔ am_mul Q e o k x y := by
  obtain ⟨a,ae⟩ := hs_central_ray w first second c ek
  have rk := am_closed w ae am_unit
  obtain ⟨_,_,add,mul⟩ := hs_action_linear w first second c.1
  have forward {x y : X} (xy : R x y) : am_mul Q e o k x y := by
    obtain ⟨b,p,v,bp,pv,ve⟩ := hs_ray_split w e x
    obtain ⟨u,pu⟩ := c.1.total p
    obtain ⟨t,vt⟩ := c.1.total v
    have bu := mul ek pu bp
    have bp' := am_congr w (am_one_right w (ad_axis w bp)) bp am_refl am_refl
    have kp := am_move w (aq_comm w bu rk) am_refl bp' am_refl
    have kv := hs_central_perp w first second c ek rk vt ve
    obtain ⟨_,kx,_⟩ := am_total w rk x
    have eq := (an_group w).single (ag_distrib w pv kp kv kx) (add pu vt xy pv)
    exact am_move w kx am_refl am_refl eq
  refine ⟨rk,fun x y => ⟨forward,?_⟩⟩
  intro m
  obtain ⟨u,xu⟩ := c.1.total x
  have uy := am_congr w (forward xu) m am_refl am_refl
  exact c.1.respects am_refl ((hs_point_rows w first second u y).2.mp uy) xu

/-- Every phase acts centrally, including on rows with several names. -/
theorem hs_phase_central (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (km : am_star Q e o k m) (unit : am_mul Q e o k m e)
    (graph : ∀ x y, R x y ↔ am_mul Q e o k x y) : hs_central K R := by
  have rk := ad_axis w unit
  constructor
  · refine hs_pair_to_action w first second ?_ ?_ ?_
    · intro x
      obtain ⟨y,xy,_⟩ := am_total w rk x
      exact ⟨y,(graph x y).mpr xy⟩
    · intro x y z xy yz
      exact (graph x z).mpr (am_move w ((graph x y).mp xy) am_refl am_refl yz)
    intro x y u v a xu yv xy
    obtain ⟨b,ka,_⟩ := am_total w rk a
    obtain ⟨_,mb,_⟩ := am_total w (am_star_axis w (am_star_rev w km)) b
    have eq := am_congr w (am_compose w (am_reverse w unit) ka mb) am_one_left am_refl am_refl
    exact aq_second w (ap_linear w xy ((graph x u).mp xu) ka) km ((graph y v).mp yv)
      (am_move w mb am_refl am_refl eq)
  intro T h x y u v xu yv
  have ux : Reverse T u x := xu
  have vy : Reverse T v y := yv
  exact (graph x y).trans (Iff.trans
    ⟨(hs_action_linear w first second h).2.2.2 xu yv,
      (hs_action_linear w first second (hs_action_reverse h)).2.2.2 ux vy⟩ (graph u v).symm)

theorem hs_center_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (R : X → X → Prop) :
    hs_central K R ↔ ∃ k m, am_star Q e o k m ∧ am_mul Q e o k m e ∧
      ∀ x y, R x y ↔ am_mul Q e o k x y := by
  constructor
  · intro c
    obtain ⟨k,ek⟩ := c.1.total e
    obtain ⟨rk,graph⟩ := hs_central_scalar w first second c ek
    obtain ⟨m,_,km,_⟩ := am_star_total w rk
    obtain ⟨_,unit,_⟩ := am_total w rk m
    have kk := (hs_action_linear w first second c.1).1 ek ek (ap_scalar w am_unit)
    have eq := ap_unique w (hs_pair_product w (am_star_rev w km) unit) kk
    exact ⟨k,m,km,am_move w unit am_refl am_refl eq,graph⟩
  rintro ⟨k,m,km,unit,graph⟩
  exact hs_phase_central w first second km unit graph

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The two tests in TableSelected have different roles. Centrality
    gives one scalar on the entire plane. The period and its moved
    witness force the square of this scalar to be the opposite unit. -/
theorem hs_selected_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (en : IntrinsicSum Q e n o) (R : X → X → Prop) :
    TableSelected K R ↔ ∃ k, am_mul Q e o k k n ∧
      ∀ x y, R x y ↔ am_mul Q e o k x y := by
  constructor
  · rintro ⟨g,c,four,x,y,z,xy,yz,ne⟩
    obtain ⟨k,m,km,_,graph⟩ := (hs_center_iff w first second R).mp ⟨g,c⟩
    have rk := am_star_axis w km
    obtain ⟨a,kk,_⟩ := am_total w rk k
    obtain ⟨u,au⟩ := g.total a
    obtain ⟨v,uv⟩ := g.total u
    have ek := (graph e k).mpr (am_one_right w rk)
    have ka := (graph k a).mpr kk
    have ve := (hs_point_rows w first second v e).2.mpr (four e k a u v ek ka au uv)
    have aa := am_compose w kk ((graph a u).mp au) ((graph u v).mp uv)
    rcases an_order_two w (am_move w aa am_refl am_refl ve) with ea|neg
    · have ax := am_compose w kk ((graph x y).mp xy) ((graph y z).mp yz)
      have zx := am_congr w ax am_one_left (am_rev ea) am_refl
      exact (ne ((hs_point_rows w first second z x).2.mp zx)).elim
    exact ⟨k,am_move w kk am_refl am_refl (an_unique w neg en),graph⟩
  rintro ⟨k,kk,graph⟩
  obtain ⟨m,_,km,_⟩ := am_star_total w (ad_axis w kk)
  have unit := an_square_inverse w en kk (an_skew w en kk km)
  obtain ⟨g,c⟩ := hs_phase_central w first second km unit graph
  refine ⟨g,c,?_,e,k,n,(graph e k).mpr (am_one_right w (ad_axis w kk)),
    (graph k n).mpr kk,fun h => an_distinct w en (am_rev ((hs_point_rows w first second n e).2.mpr h))⟩
  intro x y z u v xy yz zu uv
  have xv := (an_exact w en kk ((graph x y).mp xy) ((graph y z).mp yz)
    ((graph z u).mp zu) ((graph u v).mp uv)).1
  exact (hs_point_rows w first second v x).2.mp (am_rev xv)

/-- Exactly two central quarter-turns, up to pointwise equivalence.
    Their images of the unit are distinct, opposite and adjoint. -/
theorem hs_two_turns (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) :
    ∃ i j, ¬ SameRow Q i j ∧ IntrinsicSum Q i j o ∧ am_star Q e o i j ∧
      am_mul Q e o i j e ∧ ∀ R, TableSelected K R ↔
        (∀ x y, R x y ↔ am_mul Q e o i x y) ∨ (∀ x y, R x y ↔ am_mul Q e o j x y) := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,unit,_,ne,adj,ij,_⟩ := an_quarter w en
  obtain ⟨_,jj,_⟩ := am_total w (am_star_axis w (am_star_rev w adj)) j
  have eq := am_star_congr w (ac_star_product w adj adj ii jj) (an_self w en) am_refl
  have sq := am_move w jj am_refl am_refl eq
  refine ⟨i,j,ne,ij,adj,unit,?_⟩
  intro R
  refine (hs_selected_iff w first second en R).trans ?_
  constructor
  · rintro ⟨k,kk,h⟩
    have move {a : X} (ka : SameRow Q k a) (x y : X) : R x y ↔ am_mul Q e o a x y :=
      (h x y).trans ⟨fun t => am_move w t ka am_refl am_refl,
        fun t => am_move w t (am_rev ka) am_refl am_refl⟩
    rcases rr_square_split w ii kk with r|s
    · exact .inl (move (am_rev r))
    exact .inr (move (an_unique w s ij))
  rintro (h|h)
  · exact ⟨i,ii,h⟩
  exact ⟨j,sq,h⟩

theorem hs_turn_square (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z)
    (h : TableSelected K R) (x y : X) : Chain R R x y ↔ IntrinsicSum Q x y o := by
  obtain ⟨n,en,_⟩ := (an_group w).inverse e
  obtain ⟨k,kk,graph⟩ := (hs_selected_iff w first second en R).mp h
  constructor
  · rintro ⟨u,xu,uy⟩
    exact an_twice w en kk ((graph x u).mp xu) ((graph u y).mp uy)
  intro xy
  obtain ⟨u,xu⟩ := h.1.total x
  obtain ⟨v,uv⟩ := h.1.total u
  have xv := an_twice w en kk ((graph x u).mp xu) ((graph u v).mp uv)
  exact ⟨u,xu,(graph u y).mpr (am_move w ((graph u v).mp uv) am_refl am_refl (an_unique w xv xy))⟩

/-- No origin, sign, scalar operations or additional table are
    arguments to the half-turn test. -/
def hs_half (K : X → X → X → Prop) (x y : X) :=
  ∃ R, TableSelected K R ∧ Chain R R x y

theorem hs_group_opposite (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    hs_half K x y ↔ IntrinsicSum Q x y o := by
  constructor
  · rintro ⟨R,h,t⟩
    exact (hs_turn_square w first second h x y).mp t
  intro xy
  obtain ⟨i,_,_,_,_,_,turns⟩ := hs_two_turns w first second
  have h := (turns (am_mul Q e o i)).mpr (.inl (fun _ _ => Iff.rfl))
  exact ⟨_,h,(hs_turn_square w first second h x y).mpr xy⟩

theorem hs_half_both (sol : rax_solution Q e K L) (x y : X) :
    hs_half K x y ↔ hs_half L x y :=
  ⟨fun ⟨R,g,t⟩ => ⟨R,(hs_selected_both sol R).mp g,t⟩,
    fun ⟨R,g,t⟩ => ⟨R,(hs_selected_both sol R).mpr g,t⟩⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The zero row is the fixed set of the common square. -/
theorem hs_group_zero (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x : X) :
    hs_half K x x ↔ SameRow Q x o := by
  refine (hs_group_opposite w first second x x).trans ⟨fun h => (an_fixed w h).mp am_refl,?_⟩
  intro xo
  exact (ag_rows w xo xo am_refl).mpr ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1

/-- In the incidence definition the zero row is aligned with every
    point. In the stabilizer definition its fixed set contains only
    the zero row. The explicit zero alternative reconciles the two. -/
theorem hs_group_aligned (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    (hs_half K x x ∨ ∀ T, TableAction K T → T x x → T y y) ↔ Aligned Q x y := by
  have zero := hs_group_zero w first second x
  have line := hs_group_line w first second x y
  have atzero (yo : SameRow Q y o) : Aligned Q x y := by
    have z := (am_is_zero w).mpr yo
    exact rw_align (.inr (fun ⟨k,_,yk⟩ => z k yk))
  constructor
  · rintro (h|h)
    · have z := (am_is_zero w).mpr (zero.mp h)
      exact rw_align (.inr (fun ⟨k,xk,_⟩ => z k xk))
    obtain ⟨a,⟨_,yo⟩|⟨H,J,p,_,xy⟩⟩ := line.mp h
    · exact atzero yo
    exact (p.1.2.2 xy x).mp am_unit
  intro h
  rcases ro_cases w x with xo|nx
  · exact .inl (zero.mpr xo)
  right
  apply line.mpr
  rcases ro_cases w y with yo|ny
  · exact ⟨o,am_move w am_zero_left am_refl am_refl (am_rev yo)⟩
  obtain ⟨H,J,p,xy⟩ := rsl_orbit w (fun z => nx ((am_is_zero w).mp z))
    (fun z => ny ((am_is_zero w).mp z)) h
  obtain ⟨a,ea⟩ := p.1.1 e
  exact ⟨a,am_of p ea xy⟩

/-- Paired changes of scale reconstructed from point symmetries and
    the zero outputs. Each change preserves the lines individually.
    The two changes together must carry contacts forward. -/
def hs_guided (K : X → X → X → Prop) (H J : X → X → Prop) :=
  let along (i x : X) := hs_half K i i ∨ ∀ T, TableAction K T → T i i → T x x
  let motion (A : X → X → Prop) :=
    (∀ x, ∃ y, A x y) ∧ (∀ y, ∃ x, A x y) ∧
    ∀ {x y}, A x y → ∀ i, along i x ↔ along i y
  let hit (x y : X) := ∃ z, hs_half K z z ∧ K x y z
  motion H ∧ motion J ∧ ∀ {x y u v}, H x u → J y v → hit x y → hit u v

theorem hs_guided_contact (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (x y : X) :
    ((∃ z, hs_half K z z ∧ K x y z) ↔ Links K x y) ∧
    ((∃ z, hs_half L z z ∧ L x y z) ↔ Links L x y) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  obtain ⟨p,q⟩ := hs_links_cells w first second
  have zero := hs_group_zero w first second
  have other (z) := (hs_half_both sol z z).symm.trans (zero z)
  refine ⟨⟨?_,fun h => ⟨o,(zero o).mpr am_refl,(p x y).mp h⟩⟩,
    ⟨?_,fun h => ⟨o,(other o).mpr am_refl,(q x y).mp h⟩⟩⟩
  · rintro ⟨z,zz,xy⟩
    exact (p x y).mpr ((first _ _ _).mpr
      ((ac_move w am_refl am_refl ((zero z).mp zz)).1 ((first _ _ _).mp xy)))
  rintro ⟨z,zz,xy⟩
  exact (q x y).mpr ((second _ _ _).mpr
    ((ac_move w am_refl am_refl ((other z).mp zz)).2 ((second _ _ _).mp xy)))

theorem hs_guided_iff (w : rw_marked Q e o f M D P)
    (first : ∀ x y z, K x y z ↔ ac_compact Q e o x y z)
    (second : ∀ x y z, L x y z ↔ ac_partner Q e o x y z) (H J : X → X → Prop) :
    (hs_guided K H J ↔ pmv_pair Q H J) ∧ (hs_guided L H J ↔ pmv_pair Q H J) := by
  have sol : rax_solution Q e K L := rax_solution_iff.mpr
    (au_criterion.mpr ⟨o,f,M,D,P,w,first,second⟩)
  have transport (A : X → X → X → Prop)
      (same : ∀ R, TableAction K R ↔ TableAction A R)
      (half : ∀ x, hs_half K x x ↔ hs_half A x x)
      (hit : ∀ x y, (∃ z, hs_half A z z ∧ A x y z) ↔ Links A x y)
      (side : Equivalent Q (Links A) ∨ Equivalent (po_flip Q o) (Links A)) :
      hs_guided A H J ↔ pmv_pair Q H J := by
    have ray (i x) :
        (hs_half A i i ∨ ∀ T, TableAction A T → T i i → T x x) ↔ Aligned Q i x :=
      Iff.trans ⟨fun h => h.imp (half i).mpr (fun t T g => t T ((same T).mp g)),
        fun h => h.imp (half i).mp (fun t T g => t T ((same T).mpr g))⟩
        (hs_group_aligned w first second i x)
    have transfer : pmv_pair (Links A) H J ↔ pmv_pair Q H J := by
      rcases side with d|d
      · exact ⟨au_motion d.reverse,au_motion d⟩
      exact ⟨fun p => au_motion (an_flip w).2.1 (hs_flip_motion (hs_flip_marked w)
        (au_motion d.reverse p)),fun p => au_motion d (hs_flip_motion w p)⟩
    have axes (i x) : Aligned Q i x ↔ Aligned (Links A) i x := by
      rcases side with d|d
      · exact aligned_change d i x
      exact (mi_align w.1 (an_map w).1).symm.trans (aligned_change d i x)
    have line (i x) := (ray i x).trans (axes i x)
    refine Iff.trans ?_ transfer
    constructor
    · rintro ⟨⟨a,b,c⟩,⟨d,e',f'⟩,g⟩
      exact ⟨⟨a,b,fun t i => (line i _).symm.trans ((c t i).trans (line i _))⟩,
        ⟨d,e',fun t i => (line i _).symm.trans ((f' t i).trans (line i _))⟩,
        fun t u z => (hit _ _).mp (g t u ((hit _ _).mpr z))⟩
    rintro ⟨⟨a,b,c⟩,⟨d,e',f'⟩,g⟩
    exact ⟨⟨a,b,fun t i => (line i _).trans ((c t i).trans (line i _).symm)⟩,
      ⟨d,e',fun t i => (line i _).trans ((f' t i).trans (line i _).symm)⟩,
      fun t u z => (hit _ _).mpr (g t u ((hit _ _).mp z))⟩
  have sides := au_pair w first second
  exact ⟨transport K (fun _ => Iff.rfl) (fun _ => Iff.rfl)
      (fun _ _ => (hs_guided_contact w first second _ _).1)
      (sides.elim (fun t => .inl t.1) (fun t => .inr t.2)),
    transport L (fun R => (hs_same_group sol R).2) (fun x => hs_half_both sol x x)
      (fun _ _ => (hs_guided_contact w first second _ _).2)
      (sides.elim (fun t => .inr t.2) (fun t => .inl t.1))⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- Expansion of the standalone formula on arbitrary tables. This
    step needs neither validity nor a choice of representatives. -/
theorem hs_dual_formula :
    hs_dual K x y z ↔ ∃ i v t, hs_unit K i ∧ hs_half K x v ∧ K v y t ∧
      ((hs_half K t t ∧ hs_half K z z) ∨ ∃ H J, hs_guided K H J ∧ H i t ∧ H z i) := by
  let row := SameRow (KernelEdges K)
  let full (S : X → X → Prop) := (∀ a, ∃ b, S a b) ∧ (∀ b, ∃ a, S a b)
  let action (S : X → X → Prop) := full S ∧
    (∀ {a b c d}, row a c → row b d → S a b → S c d) ∧ KeepsLabels K S
  have act (S) : action S ↔ TableAction K S :=
    ⟨fun h => ⟨h.1.1,h.1.2,h.2.1,h.2.2⟩,fun h => ⟨⟨h.total,h.onto⟩,h.respects,h.compares⟩⟩
  let quarter (R : X → X → Prop) := action R ∧
    (∀ S, action S → ∀ {a b c d}, S a c → S b d → (R a b ↔ R c d)) ∧
    PeriodFour (KernelEdges K) R
  have turn (R) : quarter R ↔ TableSelected K R :=
    ⟨fun h => ⟨(act R).mp h.1,fun S g => h.2.1 S ((act S).mpr g),h.2.2⟩,
      fun h => ⟨(act R).mpr h.1,fun S g => h.2.1 S ((act S).mp g),h.2.2⟩⟩
  let half (a b : X) := ∃ R, quarter R ∧ Chain R R a b
  have neg (a b) : half a b ↔ hs_half K a b :=
    ⟨fun ⟨R,h,g⟩ => ⟨R,(turn R).mp h,g⟩,fun ⟨R,h,g⟩ => ⟨R,(turn R).mpr h,g⟩⟩
  let along (a b : X) := half a a ∨ ∀ S, action S → S a a → S b b
  have line (a b) : along a b ↔ (hs_half K a a ∨ ∀ S, TableAction K S → S a a → S b b) :=
    ⟨fun h => h.imp (neg a a).mp (fun t S g => t S ((act S).mpr g)),
     fun h => h.imp (neg a a).mpr (fun t S g => t S ((act S).mp g))⟩
  let motion (H : X → X → Prop) :=
    full H ∧ ∀ {a b}, H a b → ∀ i, along i a ↔ along i b
  let hit (a b : X) := ∃ v, half v v ∧ K a b v
  have cell (a b) : hit a b ↔ ∃ v, hs_half K v v ∧ K a b v :=
    ⟨fun ⟨v,h,g⟩ => ⟨v,(neg v v).mp h,g⟩,fun ⟨v,h,g⟩ => ⟨v,(neg v v).mpr h,g⟩⟩
  let coupled (H J : X → X → Prop) :=
    motion H ∧ motion J ∧ ∀ {a b c d}, H a c → J b d → hit a b → hit c d
  have pair (H J) : coupled H J ↔ hs_guided K H J := by
    constructor
    · rintro ⟨⟨⟨a,b⟩,c⟩,⟨⟨d,e⟩,f⟩,g⟩
      exact ⟨⟨a,b,fun t i => (line i _).symm.trans ((c t i).trans (line i _))⟩,
        ⟨d,e,fun t i => (line i _).symm.trans ((f t i).trans (line i _))⟩,
        fun t u h => (cell _ _).mp (g t u ((cell _ _).mpr h))⟩
    rintro ⟨⟨a,b,c⟩,⟨d,e,f⟩,g⟩
    exact ⟨⟨⟨a,b⟩,fun t i => (line i _).trans ((c t i).trans (line i _).symm)⟩,
      ⟨⟨d,e⟩,fun t i => (line i _).trans ((f t i).trans (line i _).symm)⟩,
      fun t u h => (cell _ _).mpr (g t u ((cell _ _).mp h))⟩
  change (∃ i v t, hs_unit K i ∧ half x v ∧ K v y t ∧
    ((half t t ∧ half z z) ∨ ∃ H J, coupled H J ∧ H i t ∧ H z i)) ↔ _
  constructor
  · rintro ⟨i,v,t,m,h,k,g⟩
    refine ⟨i,v,t,m,(neg x v).mp h,k,?_⟩
    rcases g with ⟨p,q⟩|⟨H,J,p,a,b⟩
    · exact .inl ⟨(neg t t).mp p,(neg z z).mp q⟩
    exact .inr ⟨H,J,(pair H J).mp p,a,b⟩
  rintro ⟨i,v,t,m,h,k,g⟩
  refine ⟨i,v,t,m,(neg x v).mpr h,k,?_⟩
  rcases g with ⟨p,q⟩|⟨H,J,p,a,b⟩
  · exact .inl ⟨(neg t t).mpr p,(neg z z).mpr q⟩
  exact .inr ⟨H,J,(pair H J).mpr p,a,b⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}

/-- The last endpoint distinguishes multiplication, the adjoint and
    the reciprocal. All three use the same paired motions. -/
theorem hs_group_operations (w : rw_marked Q e o f M D P)
    (zero : ∀ x, hs_half K x x ↔ SameRow Q x o)
    (pair : ∀ H J, hs_guided K H J ↔ pmv_pair Q H J) :
    (∀ a x y, am_mul Q e o a x y ↔
      (hs_half K a a ∧ hs_half K y y) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ H x y) ∧
    (∀ a b, am_star Q e o a b ↔
      (hs_half K a a ∧ hs_half K b b) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ J b e) ∧
    (∀ a b, ac_recip Q e o a b ↔
      (hs_half K a a ∧ hs_half K b b) ∨ ∃ H J, hs_guided K H J ∧ H e a ∧ H b e) := by
  refine ⟨?_,?_,?_⟩
  · intro a x y
    constructor
    · rintro (⟨ao,yo⟩|⟨H,J,p,ea,xy⟩)
      · exact .inl ⟨(zero a).mpr ao,(zero y).mpr yo⟩
      exact .inr ⟨H,J,(pair H J).mpr p,ea,xy⟩
    rintro (⟨ao,yo⟩|⟨H,J,p,ea,xy⟩)
    · exact .inl ⟨(zero a).mp ao,(zero y).mp yo⟩
    exact .inr ⟨H,J,(pair H J).mp p,ea,xy⟩
  · intro a b
    constructor
    · rintro (⟨ao,bo⟩|⟨H,J,p,ea,be⟩)
      · exact .inl ⟨(zero a).mpr ao,(zero b).mpr bo⟩
      exact .inr ⟨H,J,(pair H J).mpr p,ea,be⟩
    rintro (⟨ao,bo⟩|⟨H,J,p,ea,be⟩)
    · exact .inl ⟨(zero a).mp ao,(zero b).mp bo⟩
    exact .inr ⟨H,J,(pair H J).mp p,ea,be⟩
  intro a b
  constructor
  · rintro (⟨ao,bo⟩|m)
    · exact .inl ⟨(zero a).mpr ao,(zero b).mpr bo⟩
    rcases m with ⟨_,eo⟩|⟨H,J,p,ea,be⟩
    · exact (am_one_live w eo).elim
    exact .inr ⟨H,J,(pair H J).mpr p,ea,be⟩
  rintro (⟨ao,bo⟩|⟨H,J,p,ea,be⟩)
  · exact .inl ⟨(zero a).mp ao,(zero b).mp bo⟩
  exact .inr (.inr ⟨H,J,(pair H J).mp p,ea,be⟩)

theorem hs_dual_cell (w : rw_marked Q e o f M D P)
    (unit : ∀ i, hs_unit K i ↔ SameRow Q e i)
    (half : ∀ x y, hs_half K x y ↔ IntrinsicSum Q x y o)
    (pair : ∀ H J, hs_guided K H J ↔ pmv_pair Q H J) :
    hs_dual K x y z ↔ ∃ v t, IntrinsicSum Q x v o ∧ K v y t ∧ ac_recip Q e o t z := by
  refine hs_dual_formula.trans ?_
  have zero (a) : hs_half K a a ↔ SameRow Q a o :=
    (half a a).trans ⟨fun h => (an_fixed w h).mp am_refl,
      fun ao => (ag_rows w ao ao am_refl).mpr ((an_group w).reversible.toProbeSum.zero (ra_origin w) o).1⟩
  constructor
  · rintro ⟨i,v,t,u,xv,vy,h⟩
    refine ⟨v,t,(half x v).mp xv,vy,?_⟩
    rcases h with ⟨a,b⟩|⟨H,J,p,it,zi⟩
    · exact .inl ⟨(zero t).mp a,(zero z).mp b⟩
    have r : ac_recip Q i o t z := .inr (.inr ⟨H,J,(pair H J).mp p,it,zi⟩)
    exact hs_rebase_recip w (am_rev ((unit i).mp u)) am_refl r
  rintro ⟨v,t,xv,vy,tz⟩
  exact ⟨e,v,t,(unit e).mpr am_refl,(half x v).mpr xv,vy,
    ((hs_group_operations w zero pair).2.2 t z).mp tz⟩

theorem hs_group_duality (sol : rax_solution Q e K L) :
    (∀ x y z, hs_dual K x y z ↔ L x y z) ∧ (∀ x y z, hs_dual L x y z ↔ K x y z) := by
  obtain ⟨o,f,M,D,P,w,k,l⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have half := hs_group_opposite w k l
  have other (x y) := (hs_half_both sol x y).symm.trans (half x y)
  constructor
  · intro x y z
    refine (hs_dual_cell w (fun _ => hs_unit_iff w k) half
      (fun _ _ => (hs_guided_iff w k l _ _).1)).trans (Iff.trans ?_ (l x y z).symm)
    constructor
    · rintro ⟨v,t,xv,vy,tz⟩
      exact (hs_opposite_cells w xv).mpr ⟨t,(k v y t).mp vy,tz⟩
    intro h
    obtain ⟨v,xv,_⟩ := (an_group w).inverse x
    obtain ⟨t,vy,tz⟩ := (hs_opposite_cells w xv).mp h
    exact ⟨v,t,xv,(k v y t).mpr vy,tz⟩
  intro x y z
  refine (hs_dual_cell w (fun _ => hs_partner_unit w l) other
    (fun _ _ => (hs_guided_iff w k l _ _).2)).trans (Iff.trans ?_ (k x y z).symm)
  constructor
  · rintro ⟨v,t,xv,vy,tz⟩
    exact (hs_opposite_back w xv).mpr ⟨t,(l v y t).mp vy,tz⟩
  intro h
  obtain ⟨v,xv,_⟩ := (an_group w).inverse x
  obtain ⟨t,vy,tz⟩ := (hs_opposite_back w xv).mp h
  exact ⟨v,t,xv,(l v y t).mpr vy,tz⟩

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Choose the turn inside each comparison. No ordered reading,
    orientation, prescribed power or number of cuts is supplied. -/
def hs_from_lengths (Q : X → X → Prop) (e o x y z : X) :=
  ∃ m i j, IntrinsicSum Q e m o ∧ am_mul Q e o i i m ∧ IntrinsicSum Q i j o ∧
    hs_diagonal_read Q e o i j x y z

theorem hs_any_turn (w : rw_marked Q e o f M D P)
    (en : IntrinsicSum Q e m o) (ii : am_mul Q e o i i m) (opp : IntrinsicSum Q i j o) :
    hs_diagonal_read Q e o i j x y z ↔ ac_compact Q e o x y z := by
  obtain ⟨a,_,ia,_⟩ := am_star_total w (ad_axis w ii)
  have ij := am_star_move w ia am_refl (an_unique w (an_skew w en ii ia) opp)
  have unit := an_square_inverse w en ii opp
  have ne : ¬ SameRow Q i j := fun h =>
    am_one_live w ((am_zero w unit).mpr (.inl ((an_fixed w opp).mp h)))
  exact hs_diagonal_read_iff w en ii ij unit ne

theorem hs_lengths_exact (w : rw_marked Q e o f M D P) :
    hs_from_lengths Q e o x y z ↔ ac_compact Q e o x y z := by
  constructor
  · rintro ⟨m,i,j,en,ii,opp,h⟩
    exact (hs_any_turn w en ii opp).mp h
  intro h
  obtain ⟨m,en,_⟩ := (an_group w).inverse e
  obtain ⟨i,j,_,_,ii,_,_,_,_,_,opp,_⟩ := an_quarter w en
  exact ⟨m,i,j,en,ii,opp,(hs_any_turn w en ii opp).mpr h⟩

theorem hs_lengths_solution (w : rw_marked Q e o f M D P) :
    rax_solution Q e (hs_from_lengths Q e o) (hs_dual (hs_from_lengths Q e o)) := by
  have s : rax_solution Q e (hs_from_lengths Q e o) (ac_partner Q e o) :=
    rax_solution_iff.mpr (au_criterion.mpr
      ⟨o,f,M,D,P,w,fun _ _ _ => hs_lengths_exact w,fun _ _ _ => Iff.rfl⟩)
  exact hs_replace_tables s (fun _ _ _ => Iff.rfl) (hs_group_duality s).1

end

section
variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {R S T : X → X → Prop}
variable {B : X → Prop} {U V : X → X → X → Prop}

/-- Rebuild from contacts and one coherent row of unit names.
    The geometric admission test is explicit. No response, ordered
    table or agreement with a proposed solution is part of that test. -/
def hs_rebuild (K : X → X → X → Prop) (x y z : X) :=
  ∃ e o f M D P, hs_unit K e ∧ (∀ i, hs_unit K i → SameRow (Links K) e i) ∧
    rw_marked (Links K) e o f M D P ∧
    ((¬ Links K e e ∧ hs_from_lengths (Links K) e o x y z) ∨
      (Links K e e ∧ hs_dual (hs_from_lengths (Links K) e o) x y z))

/-- Coherence of units suffices for the answer to be independent of
    the presenting mark, the chart, and the choice of turn. -/
theorem hs_rebuild_select (sol : rax_solution (Links K) e U V)
    (one : hs_unit K e) (coh : ∀ i, hs_unit K i → SameRow (Links K) e i) :
    (Equivalent (Links K) (Links U) → ∀ x y z, hs_rebuild K x y z ↔ U x y z) ∧
    (Equivalent (Links K) (Links V) → ∀ x y z, hs_rebuild K x y z ↔ V x y z) := by
  obtain ⟨o,f,M,D,P,w,_,_⟩ := au_criterion.mp (rax_solution_iff.mp sol)
  have base := rax_same_mark sol (hs_lengths_solution w)
  constructor
  · intro d x y z
    constructor
    · rintro ⟨i,b,a,H,J,R,u,_,g,h⟩
      have s := hs_rebase_solution sol (coh i u)
      have off : ¬ Links K i i := fun k => (hs_face_order s).1 ((d i i).mp k)
      have cell := (h.resolve_right (fun p => off p.1)).2
      exact ((rax_same_mark s (hs_lengths_solution g)).1 x y z).mpr cell
    intro h
    exact ⟨e,o,f,M,D,P,one,coh,w,.inl
      ⟨fun k => (hs_face_order sol).1 ((d e e).mp k),(base.1 x y z).mp h⟩⟩
  intro d x y z
  constructor
  · rintro ⟨i,b,a,H,J,R,u,_,g,h⟩
    have s := hs_rebase_solution sol (coh i u)
    have on := (d i i).mpr (hs_face_order s).2
    have cell := (h.resolve_left (fun p => p.1 on)).2
    exact ((rax_same_mark s (hs_lengths_solution g)).2 x y z).mpr cell
  intro h
  exact ⟨e,o,f,M,D,P,one,coh,w,.inr ⟨(d e e).mpr (hs_face_order sol).2,(base.2 x y z).mp h⟩⟩

/-- The old table may differ at arbitrary entries. It need only
    retain the incidence relation and the unit names. -/
theorem hs_rebuild_restore (valid : hs_face K) (d : Equivalent (Links U) (Links K))
    (marks : ∀ i, hs_unit U i ↔ hs_unit K i) : ∀ x y z, hs_rebuild U x y z ↔ K x y z := by
  obtain ⟨e,h|h⟩ := hs_face_runs.mp valid
  · have sol : rax_solution (Links U) e K (hs_mate K) := (hs_input_faces h).mpr (.inl d)
    have one := (marks e).mpr ((hs_common_unit sol).1.mpr am_refl)
    exact (hs_rebuild_select sol one (fun i t => (hs_common_unit sol).1.mp ((marks i).mp t))).1 d
  have sol : rax_solution (Links U) e (hs_mate K) K := (hs_input_faces h).mpr (.inr d)
  have one := (marks e).mpr ((hs_common_unit sol).2.mpr am_refl)
  exact (hs_rebuild_select sol one (fun i t => (hs_common_unit sol).2.mp ((marks i).mp t))).2 d

theorem hs_rebuild_kept (h : hs_face K) : ∀ x y z, hs_rebuild K x y z ↔ K x y z :=
  hs_rebuild_restore h (fun _ _ => Iff.rfl) (fun _ => Iff.rfl)

end

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
