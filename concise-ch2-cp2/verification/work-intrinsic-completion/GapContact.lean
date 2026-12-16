import CentreEntry

/- Localize the norm sign argument to a single contact. A self-adjoint
   element with a positive rational square cannot be both unsigned and
   observed, even at the other endpoint of its polar contact. -/
set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Same Grid Plus Times Pairing Corner)
open PencilMoves (zero_axis)
variable {X : Type} {K L A : X → X → X → Prop} {Q : X → X → Prop}
variable {e f o i j x y z u v w a b c r t : X}
variable {D M N H : X → X → Prop}

open NativeIncidencePlane (Inverse Opposite)
variable {k : X}

/-- Only contacts fixed by the adjoint are tested. -/
def FixedCoverage (Q : X → X → Prop) (e f : X) :=
  ∀ x y, Adjoint Q e f x x → Adjoint Q e f y y → Q x y →
    Continuity.Realized Q e x ∨ Continuity.Realized Q e y

theorem cover_fixed (h : Continuity.Cover Q e) : FixedCoverage Q e f :=
  fun x y ax ay => h x y ax.1 ay.1

theorem fixed_source (d : DualTests Q e f o) (h : FixedCoverage Q e f) :
    ∃ U, Source Q e U := by
  have p := d.1.geometry.spine
  obtain ⟨_,v,_,rv,_,edge⟩ := d.1.geometry.anchor
  have neg := (anchor_edge p.incidence p.moves d.1.geometry.anchor rv).mp (p.symmetric edge)
  obtain ⟨_,z,s⟩ := neg
  have a := norm_fixed_gap p (adjoint_unit p) (adjoint_zero p)
    (show Plus Q e f e v o from p.pin z ▸ s)
  rcases h v e a (adjoint_unit p) edge with ⟨_,src,_⟩|⟨_,src,_⟩
  · exact ⟨_,src⟩
  · exact ⟨_,src⟩

theorem fixed_roots (s : OrbitSource K e f o) (c : FixedCoverage (Links K) e f) :
    CentreRoots K :=
  (roots_observation s).mpr (fixed_source s.diagonal.tests c)

theorem contact_sign (d : DualTests Q e f o) (twin : TwinRepresentative Q e f)
    (ax : Adjoint Q e f x x) (xx : Times Q e f x x r) (pr : Flow.Positive Q e r)
    (neg : Opposite Q e f x y) (ay : Adjoint Q e f y y) (yk : Inverse Q e f y k)
    (seen : Continuity.Realized Q e x ∨ Continuity.Realized Q e k) :
    NormSign Q e f x := by
  have p := d.1.geometry.spine
  have a := d.1.geometry.anchor
  have c : Abelian Q e f := dilation_order p a d.2
  have m0 := twin_mobile d twin
  obtain ⟨j,gen⟩ : ∃ j, Generator Q e j := by
    rcases seen with ⟨_,⟨⟨i,g,_⟩,_⟩,_⟩|⟨_,⟨⟨i,g,_⟩,_⟩,_⟩ <;> exact ⟨i,g⟩
  have turn := (generator_iff m0).mp gen
  have m := on_turn m0 turn
  have fx : Continuity.Finite Q e f x :=
    ⟨r,pr,bound_exact m ⟨_,adjoint_conjugate p a ax,xx⟩⟩
  rcases seen with u|v
  · obtain ⟨b,pb,bb⟩ := pos_half m pr
    rcases norm_visit_cut p a m turn ax ((Continuity.realized_iff m turn).mp u) pb with g|bd
    · exact g
    obtain ⟨_,_,ax',mul,le⟩ := norm_bound p a c bd
    obtain rfl := adjoint_unique p ax ax'
    have eq := p.incidence.rays.single mul xx
    have lb : NormBelow Q e f b r := ⟨b,norm_represented p a (pos_rep m pb),bb⟩
    exact False.elim ((norm_strict p bb).mpr (pos_nonzero m pb)
      (norm_antisymm p lb (eq ▸ le)))
  have vk := (Continuity.realized_iff m turn).mp v
  rcases norm_bounded_sign p a c m turn ay yk (norm_opposite_finite m fx neg) vk with g|⟨_,h,g⟩
  · exact .inr ⟨_,neg,g⟩
  exact .inl (sr_opp_unique m h (sr_opp_flip m neg) ▸ g)

theorem sign_contact (d : DualTests Q e f o) (twin : TwinRepresentative Q e f)
    (ax : Adjoint Q e f x x) (xx : Times Q e f x x r) (pr : Flow.Positive Q e r) :
    ∃ k, Adjoint Q e f k k ∧ Q x k ∧
      ((Continuity.Realized Q e x ∨ Continuity.Realized Q e k) → NormSign Q e f x) := by
  have p := d.1.geometry.spine
  have m := twin_mobile d twin
  have c : Abelian Q e f := dilation_order p d.1.geometry.anchor d.2
  have nx : ¬ Origin Q x := by
    intro z
    apply pos_nonzero m pr
    obtain rfl := p.pin z
    exact p.incidence.rays.single (p.times_zero_left ax.1) xx ▸ p.origin
  obtain ⟨y,k,neg,ay,yk,hit⟩ := norm_mate p d.1.geometry.anchor m ax nx
  have ny : ¬ Origin Q y := by
    obtain ⟨_,z,h⟩ := neg
    exact fun t => nx (((norm_equal p h).mpr t).symm ▸ z)
  obtain ⟨u,adj⟩ := adjoint_exists p (product_axes yk).2
  have same := p.cancel_right ny (ay.inverse p adj yk) (c yk)
  exact ⟨k,same ▸ adj,hit,contact_sign d twin ax xx pr neg ay yk⟩

theorem fixed_sign (d : DualTests Q e f o) (twin : TwinRepresentative Q e f)
    (h : FixedCoverage Q e f) (ax : Adjoint Q e f x x)
    (xx : Times Q e f x x r) (pr : Flow.Positive Q e r) : NormSign Q e f x := by
  obtain ⟨k,ak,edge,force⟩ := sign_contact d twin ax xx pr
  exact force (h _ _ ax ak edge)

#print axioms FixedCoverage
#print axioms cover_fixed
#print axioms fixed_source
#print axioms fixed_roots
#print axioms contact_sign
#print axioms sign_contact
#print axioms fixed_sign
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State
