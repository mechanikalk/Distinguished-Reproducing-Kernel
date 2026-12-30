import FoldGramMatrix
import SignedExactGeometry

set_option autoImplicit false
set_option genInjectivity false

namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw

open NativeIncidencePlane (Origin Radial Same)

variable {X : Type} {Q M D P : X → X → Prop}
variable {e o f a b c d i j k l m n p q r s t u v x y z : X}
variable {A B C G H J N U V : X → X → Prop} {R S T : X → X → Prop}
variable {K L : X → X → X → Prop}

open NativeIncidencePlane (Times)
open PencilMoves (zero_axis product_axis)
open Fibres ContactsTest Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open EdgeTest Positive ScriptSign ReversalAxis

variable {sign : Bool} {A₀ A₁ A₂ : X × X}
variable {a₀ a₁ a₂ b₀ b₁ b₂ c₀ c₁ c₂ x' y' z' : X}

/-- The ordinary determinant of the three columns of signed pairings
    divided by the product of their diagonal entries. -/
def hs_tri_det (Q : X → X → Prop) (e o : X) (sign : Bool) (A₀ A₁ A₂ : X × X) (θ : X) :=
  ∃ a b c x x' y y' z z' i d h,
    hs_form Q e o sign A₀ A₀ a ∧ hs_form Q e o sign A₁ A₁ b ∧ hs_form Q e o sign A₂ A₂ c ∧
    hs_form Q e o sign A₀ A₁ x ∧ hs_form Q e o sign A₁ A₀ x' ∧
    hs_form Q e o sign A₁ A₂ y ∧ hs_form Q e o sign A₂ A₁ y' ∧
    hs_form Q e o sign A₂ A₀ z ∧ hs_form Q e o sign A₀ A₂ z' ∧
    am_mul Q e o a b i ∧ am_mul Q e o i c d ∧ ¬ SameRow Q d o ∧
    hp_det Q e o (a,x',z) (x,b,y') (z',y,c) h ∧ hs_div Q e o h d θ

/-- In the original named geometry the normalized determinant is
    independent of all intermediate choices, down to its output name. -/
theorem hs_tri_unique (w : rw_marked Q e o f M D P) (pin : DistinctAxis Q e)
    (h : hs_tri_det Q e o sign A₀ A₁ A₂ p) (k : hs_tri_det Q e o sign A₀ A₁ A₂ q) : p=q := by
  obtain ⟨a,b,c,x,x',y,y',z,z',i,d,j,aa,bb,cc,ab,ba,bc,cb,ca,ac,m,n,nd,det,frac⟩ := h
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,u,v,t,g,l,s,r,h₀,h₁,m',n',_,det',frac'⟩ := k
  have same {A B : X × X} {a b : X} (x : hs_form Q e o sign A B a)
      (y : hs_form Q e o sign A B b) : a=b :=
    pin (rw_exact pin (hs_axis w y)) (hs_unique w x y)
  obtain rfl := same aa u
  obtain rfl := same bb v
  obtain rfl := same cc t
  obtain rfl := same ab g
  obtain rfl := same ba l
  obtain rfl := same bc s
  obtain rfl := same cb r
  obtain rfl := same ca h₀
  obtain rfl := same ac h₁
  have equiv := am_congr w n n' (am_congr w m m' am_refl am_refl) am_refl
  have rp := ad_axis w ((hs_div_exact w (am_closed w n (hs_axis w cc)) nd).mp frac)
  exact (pin (rw_exact pin rp)
    (am_rev (hs_div_unique w frac frac' (hp_det_unique w det det') equiv))).symm

/-- Both normalized formulas have the same right hand side. Its trace
    is the cyclic product plus its adjoint, and also twice its real
    part. Only the three diagonal entries need to be live. -/
theorem hs_tri_identity (w : rw_marked Q e o f M D P)
    (h₀ : Aligned Q e A₀.1) (h₁ : Aligned Q e A₁.1) (h₂ : Aligned Q e A₂.1)
    (n₀ : ¬ hs_form Q e o sign A₀ A₀ o) (n₁ : ¬ hs_form Q e o sign A₁ A₁ o)
    (n₂ : ¬ hs_form Q e o sign A₂ A₂ o) :
    ∃ θ q₀ t₀ q₁ t₁ q₂ t₂ α β ρ τ g t h,
      hs_tri_det Q e o sign A₀ A₁ A₂ θ ∧
      hs_read Q e o sign A₀.1 A₀.2 A₁.1 A₁.2 q₀ t₀ ∧
      hs_read Q e o sign A₁.1 A₁.2 A₂.1 A₂.2 q₁ t₁ ∧
      hs_read Q e o sign A₂.1 A₂.2 A₀.1 A₀.2 q₂ t₂ ∧
      hs_omega Q e o sign A₀ A₁ A₂ α ∧ am_star Q e o α β ∧
      IntrinsicSum Q α β τ ∧ am_star Q e o ρ ρ ∧ IntrinsicSum Q ρ ρ τ ∧
      (∀ u, Aligned Q e u → IntrinsicSum Q u u τ → SameRow Q ρ u) ∧
      IntrinsicSum Q t₁ t₀ g ∧ IntrinsicSum Q t₂ g t ∧
      IntrinsicSum Q e τ h ∧ IntrinsicSum Q t θ h := by
  obtain ⟨a,aa,ra,_⟩ := hs_form_value w sign (A := A₀) (B := A₀) h₀ h₀
  obtain ⟨b,bb,rb,_⟩ := hs_form_value w sign (A := A₁) (B := A₁) h₁ h₁
  obtain ⟨c,cc,rc,_⟩ := hs_form_value w sign (A := A₂) (B := A₂) h₂ h₂
  obtain ⟨x,ab,rx,_⟩ := hs_form_value w sign (A := A₀) (B := A₁) h₀ h₁
  obtain ⟨x',ba,rx',_⟩ := hs_form_value w sign (A := A₁) (B := A₀) h₁ h₀
  obtain ⟨y,bc,ry,_⟩ := hs_form_value w sign (A := A₁) (B := A₂) h₁ h₂
  obtain ⟨y',cb,ry',_⟩ := hs_form_value w sign (A := A₂) (B := A₁) h₂ h₁
  obtain ⟨z,ca,rz,_⟩ := hs_form_value w sign (A := A₂) (B := A₀) h₂ h₀
  obtain ⟨z',ac,rz',_⟩ := hs_form_value w sign (A := A₀) (B := A₂) h₀ h₂
  obtain ⟨i,aib,_⟩ := am_total w ra b
  obtain ⟨d,diag,_⟩ := am_total w (am_closed w aib rb) c
  obtain ⟨b₀,bic,_⟩ := am_total w rb c
  obtain ⟨c₀,cia,_⟩ := am_total w rc a
  have bca := hs_tri_turn w rc aib bic diag
  have cab := hs_tri_turn w ra bic cia bca
  have na := hs_form_live w n₀ a aa
  have nb := hs_form_live w n₁ b bb
  have nc := hs_form_live w n₂ c cc
  have ni := aq_live w aib na nb
  have nd := aq_live w diag ni nc
  have rd := am_closed w diag rc
  obtain ⟨l,xx,_⟩ := am_total w rx x'
  obtain ⟨m,yy,_⟩ := am_total w ry y'
  obtain ⟨n,zz,_⟩ := am_total w rz z'
  obtain ⟨u,lc,_⟩ := am_total w (am_closed w xx rx') c
  obtain ⟨v,ma,_⟩ := am_total w (am_closed w yy ry') a
  obtain ⟨r,nb',_⟩ := am_total w (am_closed w zz rz') b
  obtain ⟨q₀,t₀,first,du⟩ := hs_tri_edge w aa bb ab ba rc aib xx diag lc ni
  obtain ⟨q₁,t₁,second,dv⟩ := hs_tri_edge w bb cc bc cb ra bic yy bca ma (aq_live w bic nb nc)
  obtain ⟨q₂,t₂,third,dr⟩ := hs_tri_edge w cc aa ca ac rb cia zz cab nb' (aq_live w cia nc na)
  obtain ⟨j,xy,_⟩ := am_total w rx y
  obtain ⟨p,xyz,_⟩ := am_total w (am_closed w xy ry) z
  obtain ⟨k,rev,_⟩ := am_total w rx' y'
  obtain ⟨q,back,_⟩ := am_total w (am_closed w rev ry') z'
  obtain ⟨h,_,_,_,_,det,vu,rg,qp,sd,full⟩ :=
    hs_tri_expand w ra rb rc rx ry rz rx' ry' rz' aib diag xy xyz rev back xx yy zz lc ma nb'
  obtain ⟨θ,frac,_⟩ := hs_div_total w (hp_det_axis w det) rd
  obtain ⟨α,front,_⟩ := hs_div_total w (am_closed w xyz rz) rd
  obtain ⟨β,other,_⟩ := hs_div_total w (am_closed w back rz') rd
  have divide {x y : X} (h : hs_div Q e o x d y) : am_mul Q e o d y x :=
    aq_comm w ((hs_div_exact w rd nd).mp h) rd
  have st := ac_star_product w (ac_star_product w (hs_adjoint w ab ba)
    (hs_adjoint w bc cb) xy rev) (hs_adjoint w ca ac) xyz back
  have self := ac_star_product w (ac_star_product w (hs_adjoint w aa aa)
    (hs_adjoint w bb bb) aib aib) (hs_adjoint w cc cc) diag diag
  have star : am_star Q e o α β := by
    obtain ⟨i,di,pi⟩ := front
    obtain ⟨j,dj,qj⟩ := other
    exact ac_star_product w st (ac_star_recip w self di dj) pi qj
  obtain ⟨g,t,τ,b₁,ba',cg,trace,es,eq⟩ :=
    hs_tri_normalize w nd du dv dr (divide other) (divide front) (divide frac) vu rg qp sd full
  obtain ⟨ρ,real,twice,only⟩ := hs_tri_real w ⟨β,star,trace⟩
  exact ⟨θ,q₀,t₀,q₁,t₁,q₂,t₂,α,β,ρ,τ,g,t,b₁,
    ⟨a,b,c,x,x',y,y',z,z',i,d,h,aa,bb,cc,ab,ba,bc,cb,ca,ac,aib,diag,nd,det,frac⟩,
    first,second,third,⟨p,d,⟨j,z,⟨x,y,ab,bc,xy⟩,ca,xyz⟩,⟨i,c,⟨a,b,aa,bb,aib⟩,cc,diag⟩,nd,front⟩,
    star,trace,real,twice,only,ba',cg,es,eq⟩

#print axioms hs_tri_det
#print axioms hs_tri_unique
#print axioms hs_tri_identity
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
