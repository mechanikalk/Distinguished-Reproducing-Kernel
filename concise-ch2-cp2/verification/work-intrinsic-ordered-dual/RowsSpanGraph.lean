import FrameSummary

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 12000000
set_option maxRecDepth 20000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsSpan
open Seed Direction Generation Continuity AreaLaw
open Concise.NativeIncidenceDiagram.LocalBook
open Concise.NativeIncidenceDiagram.LocalBook.Profile
open NativeIncidencePlane (Radial Grid Plus Times)
open PencilMoves (product_axis)

variable {X : Type} {K : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o a b x y z w u v t : X}

/-- Realize a two-term combination on the point carrier. No
    representation function on equivalence classes is needed. -/
theorem rows_span_build (p : Spine Q e f o) (ra : Radial Q e a) (rb : Radial Q e b)
    (x y : X) :
    ∃ w u v, ProjectiveScale Q e a x u ∧ ProjectiveScale Q e b y v ∧ IntrinsicSum Q u v w := by
  obtain ⟨u,sx⟩ := scale_full p ra x
  obtain ⟨v,sy⟩ := scale_full p rb y
  obtain ⟨w,plus⟩ := sum_full p u v
  exact ⟨w,u,v,sx,sy,plus⟩

/-- Evaluate the entire row. Every output of the pairing arises
    from multiplying the two input readings and adding the results. -/
theorem rows_span_read (p : Spine Q e f o)
    (sx : ProjectiveScale Q e a x u) (sy : ProjectiveScale Q e b y v)
    (plus : IntrinsicSum Q u v w) (z t : X) :
    Projective.pairing Q e w z t ↔
      ∃ i j k l, Projective.pairing Q e x z i ∧ Projective.pairing Q e y z j ∧
        Times Q e f a i k ∧ Times Q e f b j l ∧ Plus Q e f k l t := by
  constructor
  · intro given
    obtain ⟨i,ri,xz,_⟩ := pair_value p x z
    obtain ⟨j,rj,yz,_⟩ := pair_value p y z
    obtain ⟨k,ak⟩ := p.product sx.1 ri
    obtain ⟨l,bl⟩ := p.product sy.1 rj
    obtain ⟨_,s⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin (product_axis ak) (product_axis bl)
    have actual := add_first p plus (scale_pairing_left p sx xz ak) (scale_pairing_left p sy yz bl) s
    exact ⟨i,j,k,l,xz,yz,ak,bl,pair_unique p actual given ▸ s⟩
  rintro ⟨_,_,_,_,xz,yz,ak,bl,s⟩
  exact add_first p plus (scale_pairing_left p sx xz ak) (scale_pairing_left p sy yz bl) s

/-- Native row span of the recovered pairing. The same w works
    simultaneously for all test points and all output labels. -/
theorem rows_span_total (r : ReturnsAt K e f o)
    (ra : Radial (Links K) e a) (rb : Radial (Links K) e b) (x y : X) :
    let Q := Links K
    ∃ w, ∀ z t, Projective.pairing Q e w z t ↔
      ∃ i j k l, Projective.pairing Q e x z i ∧ Projective.pairing Q e y z j ∧
        Times Q e f a i k ∧ Times Q e f b j l ∧ Plus Q e f k l t := by
  intro Q
  obtain ⟨w,_,_,sx,sy,plus⟩ := rows_span_build r.spine ra rb x y
  exact ⟨w,rows_span_read r.spine sx sy plus⟩

/-- The incidence row is determined by the two pairings against
    the original marked points. Representatives can still differ. -/
theorem rows_span_two_columns (p : Spine Q e f o) :
    SameRow Q u v ↔ ∀ z, z=e ∨ z=f →
      ∃ t, Projective.pairing Q e u z t ∧ Projective.pairing Q e v z t := by
  obtain ⟨h,k,gu⟩ := p.cover u
  obtain ⟨i,j,gv⟩ := p.cover v
  obtain ⟨ue,uf⟩ := SymmetryTest.frame_pairings p gu
  obtain ⟨ve,vf⟩ := SymmetryTest.frame_pairings p gv
  constructor
  · intro row z mark
    obtain ⟨rfl,rfl⟩ := p.incidence.coords p.moves gu gv row
    rcases mark with rfl|rfl
    · exact ⟨_,ue,ve⟩
    exact ⟨_,uf,vf⟩
  intro axes
  obtain ⟨_,a1,a2⟩ := axes e (.inl rfl)
  obtain ⟨_,b1,b2⟩ := axes f (.inr rfl)
  obtain rfl := (pair_unique p ue a1).trans (pair_unique p a2 ve)
  obtain rfl := (pair_unique p uf b1).trans (pair_unique p b2 vf)
  exact p.labels gu gv

#print axioms rows_span_build
#print axioms rows_span_read
#print axioms rows_span_total
#print axioms rows_span_two_columns
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.RowsSpan
