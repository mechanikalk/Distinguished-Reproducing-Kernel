import SignedCorrection

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {sign : Bool} {K L : X → X → X → Prop}
variable {A B C F G T U V W Z : X × X × X}

/-- The pole, with all three triples tied to their plane representatives. -/
def hp_polar (Q : X → X → Prop) (e o f : X) (sign : Bool)
    (A : X × X × X) (x : X) (B : X × X × X) (y : X) (T : X × X × X) (p : X) :=
  hp_coords Q e o f A x ∧ hp_coords Q e o f B y ∧ hp_coords Q e o f T p ∧
    ∃ C, hp_wedge Q e o A B C ∧ hp_correct Q e o sign C T

theorem hp_polar_total (w : rw_marked Q e o f M D P) (sign : Bool)
    (xa : hp_coords Q e o f A x) (yb : hp_coords Q e o f B y) :
    ∃ T p, hp_polar Q e o f sign A x B y T p := by
  obtain ⟨C,T,p,ab,ct,tp,_⟩ := hp_construct w sign xa yb
  exact ⟨T,p,xa,yb,tp,C,ab,ct⟩

/-- The only inputs to this determinant are four signed point pairings. -/
def hp_exterior (Q : X → X → Prop) (e o : X) (sign : Bool)
    (a x b y c u d v r : X) :=
  ∃ i j k l, hs_pair Q e o sign a x c u i ∧ hs_pair Q e o sign a x d v j ∧
    hs_pair Q e o sign b y c u k ∧ hs_pair Q e o sign b y d v l ∧ hp_minor Q e o i j k l r

theorem hp_read_dot (w : rw_marked Q e o f M D P)
    (xa : hp_coords Q e o f A x) (zt : hp_coords Q e o f T z)
    (ct : hp_correct Q e o sign C T) (h : hs_pair Q e o sign A.1 x T.1 z r) :
    hp_dot Q e o A C r := by
  obtain ⟨_,dot⟩ := hp_dot_total w xa.1 C
  have eq := hs_unique w (hp_evaluate w xa zt ct dot) h
  obtain ⟨i,j,k,t,ai,bj,ck,jk,it⟩ := dot
  exact ⟨i,j,k,t,ai,bj,ck,jk,(ag_rows w am_refl am_refl eq).mp it⟩

/-- First argument linear. The determinant gives the pairing with the
    SECOND pole first. No independence or nonnull premise is needed. -/
theorem hp_lagrange_minor (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s)
    (af : hs_pair Q e o sign A.1 x F.1 u i) (ag : hs_pair Q e o sign A.1 x G.1 v j)
    (bf : hs_pair Q e o sign B.1 y F.1 u k) (bg : hs_pair Q e o sign B.1 y G.1 v l) :
    hp_minor Q e o i j k l r ↔ hs_pair Q e o sign Z.1 s T.1 p r := by
  obtain ⟨xa,yb,tp,C,ab,ct⟩ := left
  obtain ⟨uf,vg,zs,W,fg,wz⟩ := right
  obtain ⟨U,fu,hu⟩ := hp_correct_total w sign uf.1
  obtain ⟨V,gv,hv⟩ := hp_correct_total w sign vg.1
  have uv := hp_correct_wedge w fu gv wz fg
  have au := hp_read_dot w xa uf (hp_correct_rev w fu) af
  have av := hp_read_dot w xa vg (hp_correct_rev w gv) ag
  have bu := hp_read_dot w yb uf (hp_correct_rev w fu) bf
  have bv := hp_read_dot w yb vg (hp_correct_rev w gv) bg
  have hc := hp_wedge_axes w yb.1 ab
  have det := hp_binet w (r := r) hu hv ab uv au av bu bv
  constructor
  · intro h
    obtain ⟨_,dot⟩ := hp_dot_total w hc Z
    have eq := hp_minor_unique w (hp_binet w hu hv ab uv au av bu bv dot) h
    obtain ⟨i',j',k',t',ai,bj,ck,jk,it⟩ := dot
    have cz : hp_dot Q e o C Z r :=
      ⟨i',j',k',t',ai,bj,ck,jk,(ag_rows w am_refl am_refl eq).mp it⟩
    exact hp_evaluate w zs tp ct (hp_dot_swap w zs.1 cz)
  exact fun h => det (hp_dot_swap w hc (hp_read_dot w zs tp ct h))

theorem hp_lagrange (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s) :
    hp_exterior Q e o sign A.1 x B.1 y F.1 u G.1 v r ↔ hs_pair Q e o sign Z.1 s T.1 p r := by
  constructor
  · rintro ⟨_,_,_,_,af,ag,bf,bg,h⟩
    exact (hp_lagrange_minor w left right af ag bf bg).mp h
  intro h
  obtain ⟨i,af⟩ := hs_total w sign left.1.1.1 right.1.1.1 x u
  obtain ⟨j,ag⟩ := hs_total w sign left.1.1.1 right.2.1.1.1 x v
  obtain ⟨k,bf⟩ := hs_total w sign left.2.1.1.1 right.1.1.1 y u
  obtain ⟨l,bg⟩ := hs_total w sign left.2.1.1.1 right.2.1.1.1 y v
  exact ⟨i,j,k,l,af,ag,bf,bg,(hp_lagrange_minor w left right af ag bf bg).mpr h⟩

theorem hp_mixed (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s)
    (h : hp_exterior Q e o sign A.1 x B.1 y F.1 u G.1 v r)
    (g : hs_pair Q e o sign T.1 p Z.1 s t) :
    am_star Q e o r t := hs_adjoint w ((hp_lagrange w left right).mp h) g

theorem hp_norm (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) :
    hp_exterior Q e o sign A.1 x B.1 y A.1 x B.1 y r ↔ hs_pair Q e o sign T.1 p T.1 p r :=
  hp_lagrange w left left

theorem hp_modulus (w : rw_marked Q e o f M D P)
    (left : hp_polar Q e o f sign A x B y T p) (right : hp_polar Q e o f sign F u G v Z s)
    (h : hp_exterior Q e o sign A.1 x B.1 y F.1 u G.1 v r)
    (g : hs_pair Q e o sign T.1 p Z.1 s t) (rt : am_mul Q e o r t i) :
    am_star Q e o r t ∧ am_star Q e o t r ∧ am_mul Q e o t r i := by
  have star := hp_mixed w left right h g
  exact ⟨star,am_star_rev w star,aq_comm w rt (hs_axis w g)⟩

#print axioms hp_polar
#print axioms hp_polar_total
#print axioms hp_exterior
#print axioms hp_read_dot
#print axioms hp_lagrange_minor
#print axioms hp_lagrange
#print axioms hp_mixed
#print axioms hp_norm
#print axioms hp_modulus
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
