import ReturnHomogeneousNorms

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open Seed OrbitPlane OrbitPlane.Polar OrbitPlane.Polar.Reproduction
open Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Grid Plus Times)
open PencilMoves (zero_axis product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b c d h i j k l m x y z w u v t : X}

open NativeIncidenceDiagram (Area)

open MotionTest Fibres ContactsTest Readings Probes
open RootCell Cycle ScriptLimit OrbitTest SymmetryTest RankTest ReflectionTest
open Release RayCycle RowsTurn Temperature Ordered PolarCode
open NativeIncidencePlane (Power Same)
open EdgeTest

open Positive ScriptSign
open ReversalAxis
variable {D : X → X → Prop}

open HistoricalGram
variable {s : Bool} {q r : X} {A B C U V W : X × X × X}


/-- Measure by the actual retained and discarded components. No determinant,
off-diagonal entry or complementary-sum identity occurs in this definition. -/
def hg_read (Q : X → X → Prop) (e f o : X) (s : Bool)
    (A B : X × X × X) (q t : X) :=
  ∃ u v U W k r m, hg_form Q e f s A A u ∧ hg_form Q e f s B B v ∧
    ¬ Origin Q u ∧ ¬ Origin Q v ∧ hg_project Q e f o s A B U W k ∧
    hg_form Q e f s U U r ∧ hg_form Q e f s W W m ∧ Times Q e f q u r ∧ Times Q e f t u m

theorem hg_ratios (p : Spine Q e f o) (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (xx : hg_form Q e f s A A u) (yy : hg_form Q e f s B B v)
    (xy : hg_form Q e f s A B a) (yx : hg_form Q e f s B A b)
    (nv : ¬ Origin Q v) (kv : Times Q e f k v a)
    (kb : Times Q e f k b m) (mr : Plus Q e f m r u) :
    hg_read Q e f o s A B q t ↔ ¬ Origin Q u ∧ Times Q e f q u r ∧ Times Q e f t u m := by
  obtain ⟨U,W,j,l,z,proj,one,_,_,_,_,ww,uu,_,_,_,_,jv,jb,lz,_⟩ :=
    hg_split p ha hb xx yy xy yx nv
  have jk := p.cancel_right nv jv kv
  subst j
  have lm := p.incidence.rays.single jb kb
  subst l
  have zr := (Seed.moves p.incidence p.moves).cancel p.origin lz mr
  subst z
  refine ⟨?_,fun h => ⟨u,v,U,W,k,r,m,xx,yy,h.1,nv,proj,uu,ww,h.2⟩⟩
  rintro ⟨i,_,C,V,h,c,d,ii,_,ni,_,other,cc,vv,qi,ti⟩
  have iu := hg_unique p ii xx
  subst i
  obtain ⟨rfl,rfl,_⟩ := one _ _ _ other
  obtain rfl := hg_unique p cc uu
  obtain rfl := hg_unique p vv ww
  exact ⟨ni,qi,ti⟩

/-- The signed chart metric is exactly the normalized component measurement.
The null boundary is excluded in both directions. -/
theorem hg_metric (p : Spine Q e f o) (anc : Anchor Q e) (comm : Abelian Q e f)
    (g : Grid Q e f a b x) (h : Grid Q e f c d y) (s : Bool) (q t : X) :
    Projective.metric Q e s x y q t ↔ hg_read Q e f o s (e,a,b) (e,c,d) q t := by
  have ha : hg_vector Q e (e,a,b) := ⟨.inl rfl,g.1,g.2.1⟩
  have hb : hg_vector Q e (e,c,d) := ⟨.inl rfl,h.1,h.2.1⟩
  obtain ⟨u,_,xx,_⟩ := form_value p s x x
  obtain ⟨v,_,yy,_⟩ := form_value p s y y
  obtain ⟨i,_,xy,_⟩ := form_value p s x y
  obtain ⟨j,_,yx,_⟩ := form_value p s y x
  have aa := (hg_lift p g g s u).mpr xx
  have bb := (hg_lift p h h s v).mpr yy
  have ab := (hg_lift p g h s i).mpr xy
  have ba := (hg_lift p h g s j).mpr yx
  have dom := HistoricalGram.pair_domain p xx yy
  rcases p.split (form_hermitian p yy yy).1 with ov|nv
  · refine ⟨fun m => (dom.mp (reading_domain p m)).2 ov |>.elim,?_⟩
    rintro ⟨_,_,_,_,_,_,_,_,hh,_,no,_⟩
    exact (no (hg_unique p bb hh ▸ ov)).elim
  obtain ⟨_,_,_,_,_,_,_,kv,_,_,_,kb,_,mr,_,_,_,_,_,_,_,eq⟩ :=
    HistoricalGram.split_norms p anc comm xx yy xy yx nv
  apply Iff.trans _ (hg_ratios p ha hb aa bb ab ba nv kv kb mr).symm
  constructor
  · intro met
    have nu := (dom.mp (reading_domain p met)).1
    exact ⟨nu,(eq nu q t).mp met⟩
  exact fun m => (eq m.1 q t).mpr m.2

#print axioms hg_read
#print axioms hg_ratios
#print axioms hg_metric

end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
