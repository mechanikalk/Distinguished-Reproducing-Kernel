import ReturnUnitPole
import ReturnUnitAffine
import ReturnCorChart

set_option autoImplicit false
set_option genInjectivity false
set_option maxHeartbeats 30000000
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

namespace UnitExterior
variable {s : mg_side Q e f} {q r : X} {A B C F U V W : X × X × X}
variable {L M N R S T H J P : X × X}


/-- Ordinary minors for volume, independent of the chosen root. -/
def plain_wedge (Q : X → X → Prop) (e f : X) (A B U : X × X × X) :=
  minor Q e f (A.2.1,B.2.1) (A.2.2,B.2.2) U.1 ∧
  minor Q e f (A.2.2,B.2.2) (A.1,B.1) U.2.1 ∧
  minor Q e f (A.1,B.1) (A.2.1,B.2.1) U.2.2

/-- Expansion of det[A;B;C] along the last row using the usual unsigned
orientation. This definition uses no Hermitian form or adjoint. -/
def volume (Q : X → X → Prop) (e f : X) (A B C : X × X × X) (u : X) :=
  ∃ W x y z w, plain_wedge Q e f A B W ∧ Times Q e f C.1 W.1 x ∧
    Times Q e f C.2.1 W.2.1 y ∧ Times Q e f C.2.2 W.2.2 z ∧ Plus Q e f y z w ∧ Plus Q e f x w u

theorem volume_value (p : Spine Q e f o) (ha : hg_vector Q e A) (hb : hg_vector Q e B)
    (hc : hg_vector Q e C) : ∃ u, volume Q e f A B C u := by
  obtain ⟨s,_,pos,_⟩ := mg_sides_spine p
  obtain ⟨W,valid,g⟩ := wedge_value p s ha hb
  have h : plain_wedge Q e f A B W := ⟨g.1,oriented_pos p pos g.2.1,oriented_pos p pos g.2.2⟩
  obtain ⟨_,x'⟩ := p.product hc.1 valid.1
  obtain ⟨_,y'⟩ := p.product hc.2.1 valid.2.1
  obtain ⟨_,z'⟩ := p.product hc.2.2 valid.2.2
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,w'⟩ := ops.sum_exists p.origin (product_axis y') (product_axis z')
  obtain ⟨_,g⟩ := ops.sum_exists p.origin (product_axis x') w'.1
  exact ⟨_,_,_,_,_,_,h,x',y',z',w',g⟩

theorem volume_riesz (p : Spine Q e f o) (comm : Abelian Q e f)
    (l : pole Q e f s A B U) (v' : volume Q e f A B C u) : mg_form Q e f s C U u := by
  obtain ⟨W,_,_,_,_,w',a',b',c',add,total⟩ := v'
  obtain ⟨W',g,star⟩ := l
  have eq := minor_single p w'.1 g.1
  have sl : hg_slot Q e f C.1 U.1 _ := ⟨_,star.1.reverse p,eq ▸ a'⟩
  rcases mg_cases p s with pos|neg
  · have same : W=W' := hg_eq eq
      (minor_single p w'.2.1 (oriented_pos p pos g.2.1))
      (minor_single p w'.2.2 (oriented_pos p pos g.2.2))
    subst W'
    exact ⟨_,_,_,_,sl,⟨_,star.2.1.reverse p,b'⟩,⟨_,star.2.2.reverse p,c'⟩,add,
      (mg_pos p pos).mpr total⟩
  · have ops := Seed.moves p.incidence p.moves
    obtain ⟨_,b''⟩ := p.product (product_axes b').1 star.2.1.radial
    obtain ⟨_,c''⟩ := p.product (product_axes c').1 star.2.2.radial
    obtain ⟨_,diff⟩ := ops.sum_exists p.origin (product_axis b'') (product_axis c'')
    have ny := p.left_dist (minor_reverse p comm w'.2.1 (oriented_neg p comm neg g.2.1)) b' b'' (p.times_zero_right (product_axes b').1)
    have nz := p.left_dist (minor_reverse p comm w'.2.2 (oriented_neg p comm neg g.2.2)) c' c'' (p.times_zero_right (product_axes c').1)
    have zero := p.plus_medial add diff ny nz (ops.plus_zero (zero_axis p.origin) p.origin)
    have back := add_chain p (ops.commute p.origin zero) (ops.commute p.origin total)
      (ops.commute p.origin (ops.plus_zero (product_axis a') p.origin))
    exact ⟨_,_,_,_,sl,⟨_,star.2.1.reverse p,b''⟩,⟨_,star.2.2.reverse p,c''⟩,diff,(mg_neg p neg).mpr back⟩

theorem corrected_riesz (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hc : hg_vector Q e C)
    (l : pole Q e f s A B U) : mg_form Q e f s C U u ↔ volume Q e f A B C u := by
  obtain ⟨_,val⟩ := volume_value p ha hb hc
  exact ⟨fun h => mg_unique p (volume_riesz p comm l val) h ▸ val,volume_riesz p comm l⟩

theorem swap_triple (p : Spine Q e f o) (comm : Abelian Q e f)
    (bc : Times Q e f b c i) (ac : Times Q e f a c j) (ai : Times Q e f a i k) :
    Times Q e f b j k := by
  obtain ⟨_,ab⟩ := p.product (product_axes ac).1 (product_axes bc).1
  exact hg_chain p (comm ab) ac (p.associate ab bc ai)

theorem cyclic_zero (p : Spine Q e f o) (comm : Abelian Q e f)
    {g : X} (l : minor Q e f (b,h) (c,g) i) (m' : minor Q e f (c,g) (a,d) j)
    (n : minor Q e f (a,d) (b,h) k)
    (ai : Times Q e f a i x) (bj : Times Q e f b j y) (ck : Times Q e f c k z)
    (yz : Plus Q e f y z w) (sum : Plus Q e f x w u) : u=o := by
  obtain ⟨_,_,bg,hc,t⟩ := l
  obtain ⟨_,_,cd,ga,v'⟩ := m'
  obtain ⟨_,_,ah,db,r⟩ := n
  obtain ⟨_,abg⟩ := p.product (product_axes ai).1 (product_axis bg)
  obtain ⟨_,bcd⟩ := p.product (product_axes bj).1 (product_axis cd)
  obtain ⟨_,cah⟩ := p.product (product_axes ck).1 (product_axis ah)
  have ax := p.left_dist t (swap_triple p comm ah (comm hc) cah) ai abg
  have by' := p.left_dist v' (swap_triple p comm bg (comm ga) abg) bj bcd
  have cz := p.left_dist r (swap_triple p comm cd (comm db) bcd) ck cah
  have ops := Seed.moves p.incidence p.moves
  exact ops.cancel p.origin (add_chain p ax sum (add_chain p by' yz cz))
    (ops.plus_zero (product_axis cah) p.origin)

theorem reverse_columns (comm : Abelian Q e f) (h : minor Q e f (a,b) (c,d) u) :
    minor Q e f (d,c) (b,a) u := by
  obtain ⟨_,_,x',y',z'⟩ := h
  exact ⟨_,_,comm x',comm y',z'⟩

theorem incident (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (l : pole Q e f s A B U) :
    mg_form Q e f s A U o ∧ mg_form Q e f s B U o := by
  obtain ⟨_,v'⟩ := volume_value p ha hb ha
  obtain ⟨_,v''⟩ := volume_value p ha hb hb
  have first := volume_riesz p comm l v'
  have second := volume_riesz p comm l v''
  obtain ⟨_,_,_,_,_,h,x',y',z',add,sum⟩ := v'
  obtain ⟨_,_,_,_,_,g,i',j',k',plus,total⟩ := v''
  exact ⟨cyclic_zero p comm h.1 h.2.1 h.2.2 x' y' z' add sum ▸ first,
    cyclic_zero p comm (reverse_columns comm g.1) (reverse_columns comm g.2.2)
      (reverse_columns comm g.2.1) i' k' j' ((Seed.moves p.incidence p.moves).commute p.origin plus) total ▸ second⟩

theorem slot_zero (p : Spine Q e f o) (h : Adjoint Q e f a b) :
    hg_slot Q e f o a o := ⟨_,h,p.times_zero_left h.1⟩

theorem slot_unit (p : Spine Q e f o) (h : Adjoint Q e f a b) :
    hg_slot Q e f e a b := ⟨_,h,p.unit_left h.1⟩

theorem coordinate_forms (p : Spine Q e f o) (s : mg_side Q e f) (h : hg_star Q e f U W) :
    mg_form Q e f s (e,o,o) U W.1 ∧
    ∃ y z, mg_sign Q e f s o W.2.1 y ∧ mg_sign Q e f s o W.2.2 z ∧
      mg_form Q e f s (o,e,o) U y ∧ mg_form Q e f s (o,o,e) U z := by
  have ops := Seed.moves p.incidence p.moves
  obtain ⟨_,_,y⟩ := mg_sign_value p s (zero_axis p.origin) h.2.1.1
  obtain ⟨_,_,z⟩ := mg_sign_value p s (zero_axis p.origin) h.2.2.1
  have id' : mg_sign Q e f s W.1 o W.1 := by
    exact ⟨_,p.times_zero_right (product_axes s.property).1,ops.plus_zero h.1.1 p.origin⟩
  exact ⟨⟨_,_,_,_,slot_unit p h.1,slot_zero p h.2.1,slot_zero p h.2.2,
      ops.plus_zero (zero_axis p.origin) p.origin,id'⟩,
    _,_,y,z,⟨_,_,_,_,slot_zero p h.1,slot_unit p h.2.1,slot_zero p h.2.2,
      ops.plus_zero h.2.1.1 p.origin,y⟩,
    ⟨_,_,_,_,slot_zero p h.1,slot_zero p h.2.1,slot_unit p h.2.2,
      ops.commute p.origin (ops.plus_zero h.2.2.1 p.origin),z⟩⟩

theorem sign_cancel (p : Spine Q e f o) (h : mg_sign Q e f s o a u)
    (g : mg_sign Q e f s o b v) (eq : u=v) : a=b := by
  subst v
  have ops := Seed.moves p.incidence p.moves
  rcases mg_cases p s with pos|neg
  · exact ops.cancel p.origin ((mg_pos p pos).mp h) ((mg_pos p pos).mp g)
  exact ops.cancel p.origin (ops.commute p.origin ((mg_neg p neg).mp h))
    (ops.commute p.origin ((mg_neg p neg).mp g))

theorem right_nondegenerate (p : Spine Q e f o) (hu : hg_vector Q e U) (hv : hg_vector Q e V)
    (agree : ∀ C u, hg_vector Q e C → mg_form Q e f s C U u → mg_form Q e f s C V u) : U=V := by
  obtain ⟨_,h,j,_⟩ := hg_star_exists p hu
  obtain ⟨_,g,k',_⟩ := hg_star_exists p hv
  obtain ⟨a',_,_,x',y',b',c'⟩ := coordinate_forms p s h
  obtain ⟨d',_,_,u',v',i',l'⟩ := coordinate_forms p s g
  have live : Radial Q e e := .inl rfl
  have rz := zero_axis (e:=e) p.origin
  have first := mg_unique p (agree (e,o,o) _ ⟨live,rz,rz⟩ a') d'
  have second := sign_cancel p x' u' (mg_unique p (agree (o,e,o) _ ⟨rz,live,rz⟩ b') i')
  have third := sign_cancel p y' v' (mg_unique p (agree (o,o,e) _ ⟨rz,rz,live⟩ c') l')
  obtain rfl := hg_eq first second third
  exact hg_eq (adjoint_unique p j.1 k'.1) (adjoint_unique p j.2.1 k'.2.1)
    (adjoint_unique p j.2.2 k'.2.2)

/-- The coordinate construction is equivalent to the volume equation.
In particular a candidate satisfying that equation is forced to be the pole. -/
theorem riesz_iff_pole (p : Spine Q e f o) (comm : Abelian Q e f)
    (ha : hg_vector Q e A) (hb : hg_vector Q e B) (hu : hg_vector Q e U) :
    (∀ C u, hg_vector Q e C → volume Q e f A B C u → mg_form Q e f s C U u) ↔
      pole Q e f s A B U := by
  refine ⟨?_,fun h _ _ _ => volume_riesz p comm h⟩
  intro g
  obtain ⟨V,l,_⟩ := pole_value p s ha hb
  have eq := right_nondegenerate p (s:=s) (pole_vector l) hu
    (fun _ _ hc form => g _ _ hc ((corrected_riesz p comm ha hb hc l).mp form))
  exact eq ▸ l

/-- The normalized reading survives a common nonzero change of volume,
which multiplies both poles by the adjoint of the volume factor. -/
theorem polarLineSpread_volume_independent (p : Spine Q e f o) (comm : Abelian Q e f)
    {U' V' : X × X × X} (l : pole Q e f s A B U) (r : pole Q e f s C F V)
    (adj : Adjoint Q e f a b) (na : ¬ Origin Q a) (sc : hg_scale Q e f b U U')
    (sd : hg_scale Q e f b V V') :
    polar Q e f o s A B C F q t ↔ mg_read Q e f o s U' V' q t :=
  (polar_iff p l r).trans (mg_rescaling p comm sc sd (adj.live p na) (adj.live p na))

/-- One recovered chart supports both signs. Every homogeneous pair
has a unique constructed pole and every quadruple has an exterior pairing.
The projection readings exist exactly on the non-null determinant domain. -/
theorem exterior_from_return (proof : Concise.ContactInput.datum Q) :
    ∃ (Y : Type) (R : Y → Y → Prop) (E I O : Y),
      cor_chart Q R E I O ∧
      (∃ l r : mg_side R E I, l.val=E ∧ Plus R E I E r.val O ∧ l ≠ r ∧
        (∀ z : mg_side R E I, z=l ∨ z=r) ∧
        (∀ x y z, rf_value R (Deflect R E) E x y z ↔
          ∃ a b, mg_affine R E I l x y a ∧ Times R E I a a b ∧ Times R E I a b z) ∧
        (∀ x y z, rf_partner R (Deflect R E) E x y z ↔
          ∃ a b c, mg_affine R E I r x y a ∧ Times R E I a a b ∧ Times R E I a b c ∧
            NativeIncidencePlane.Reciprocal R E I c z)) ∧
      (∀ x y, ∃ a b c d, Grid R E I a b x ∧ Grid R E I c d y ∧
        ∀ s q t, mg_measure R E I s x y q t ↔ mg_read R E I O s (E,a,b) (E,c,d) q t) ∧
      (∀ s A B, hg_vector R E A → hg_vector R E B →
        ∃ U, pole R E I s A B U ∧ hg_vector R E U ∧ (∀ V, pole R E I s A B V → V=U) ∧
          (∀ V, hg_vector R E V → (∀ C u, hg_vector R E C → volume R E I A B C u →
            mg_form R E I s C V u) → V=U) ∧
          mg_form R E I s A U O ∧ mg_form R E I s B U O ∧
          (∀ C u, hg_vector R E C → (mg_form R E I s C U u ↔ volume R E I A B C u)) ∧
          (∀ u, mg_form R E I s U U u ↔ pairing R E I s A B A B u)) ∧
      (∀ s A B C F, hg_vector R E A → hg_vector R E B → hg_vector R E C → hg_vector R E F →
        (∃ a, pairing R E I s A B C F a ∧ ∀ b, pairing R E I s A B C F b → b=a) ∧
        (∀ U V a, pole R E I s A B U → pole R E I s C F V →
          (mg_form R E I s U V a ↔ pairing R E I s C F A B a)) ∧
        (∀ q t, polar R E I O s A B C F q t ↔ eta R E I s A B C F t ∧ Plus R E I t q E) ∧
        (∀ u v, pairing R E I s A B A B u → pairing R E I s C F C F v →
          ((¬ Origin R u ∧ ¬ Origin R v) ↔ ∃ q t, polar R E I O s A B C F q t ∧
            (∀ i j, polar R E I O s A B C F i j → i=q ∧ j=t) ∧
            Plus R E I q t E ∧ Adjoint R E I q q ∧ Adjoint R E I t t)) ∧
        (∀ L M J N A' B' C' F' a b q t,
          transform R E I L M A B A' B' → minor R E I L M a → ¬ Origin R a →
          transform R E I J N C F C' F' → minor R E I J N b → ¬ Origin R b →
          (polar R E I O s A B C F q t ↔ polar R E I O s A' B' C' F' q t))) := by
  obtain ⟨Y,R,E,I,O,chart⟩ := cor_present proof
  have p := chart.1.1.spine
  have comm : Abelian R E I := cx_ab chart.1
  refine ⟨Y,R,E,I,O,chart,?_,?_,?_,?_⟩
  · obtain ⟨l,r,pos,neg,ne,both⟩ := mg_sides chart.1
    exact ⟨l,r,pos,neg,ne,both,fun _ _ _ => mg_first chart.1 pos,fun _ _ _ => mg_second chart.1 neg⟩
  · intro x y
    obtain ⟨_,_,g⟩ := p.cover x
    obtain ⟨_,_,h⟩ := p.cover y
    exact ⟨_,_,_,_,g,h,fun _ _ _ => mg_metric chart.1 g h⟩
  · intro s A B ha hb
    obtain ⟨_,l,one⟩ := pole_value p s ha hb
    have h := incident p comm ha hb l
    exact ⟨_,l,pole_vector l,one,
      fun _ hv g => one _ ((riesz_iff_pole p comm ha hb hv).mp g),h.1,h.2,fun _ _ hc => corrected_riesz p comm ha hb hc l,
      fun _ => pole_norm p comm ha hb l⟩
  intro s A B C F ha hb hc hf
  obtain ⟨_,_,g⟩ := pairing_value p s ha hb hc hf
  exact ⟨⟨_,g,fun _ h => pairing_unique p h g⟩,
    fun _ _ _ l r => mixed_lagrange p comm ha hb hc hf l r,
    fun _ _ => polarLineSpread_formula p comm ha hb hc hf,
    fun _ _ => line_domain p comm ha hb hc hf,
    fun _ _ _ _ _ _ _ _ _ _ _ _ => polarLineSpread_basis_change p comm ha hb hc hf⟩

#print axioms plain_wedge
#print axioms volume
#print axioms volume_value
#print axioms volume_riesz
#print axioms corrected_riesz
#print axioms swap_triple
#print axioms cyclic_zero
#print axioms reverse_columns
#print axioms incident
#print axioms slot_zero
#print axioms slot_unit
#print axioms coordinate_forms
#print axioms sign_cancel
#print axioms right_nondegenerate
#print axioms riesz_iff_pole
#print axioms polarLineSpread_volume_independent
#print axioms exterior_from_return

end UnitExterior
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Joint
