import EnergyScale


set_option genInjectivity false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
open Seed Direction Generation Continuity AreaLaw
open NativeIncidencePlane (Origin Radial Plus Times)
open PencilMoves (product_axis zero_axis)
open Concise.NativeIncidenceDiagram.LocalBook.Profile.Projective (Mark)

variable {X : Type} {Q : X → X → Prop} {K L : X → X → X → Prop}
variable {e f o x y z a b c d r s t u v m w : X}

open Growth


open Thermal
variable {κ ℓ τ : X} {B : (X → Prop) → X → Prop} {S : X → Prop}

theorem halve (r : ReturnsAt K e f o) (sx : SquareValue (Links K) e f x)
    (nx : ¬ Origin (Links K) x) :
    ∃ y, SquareValue (Links K) e f y ∧ (¬ Origin (Links K) y) ∧
      Plus (Links K) e f y y x ∧ NormLess (Links K) e y x := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  have re : Radial (Links K) e e := .inl rfl
  obtain ⟨t,dbl⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin re re
  have se := unit_square p
  have st := square_sum p anc se se dbl
  have nt := norm_sum_live p se se p.unit dbl
  obtain ⟨y,ry,yt,_⟩ := p.divide_right dbl.1 nt (norm_square_fixed p sx).1
  have ny := (factors p yt nx).1
  have sy := square_remove p (unit_central ab) st nt (ab yt) sx
  have add := p.left_dist dbl (p.unit_right ry) (p.unit_right ry) yt
  exact ⟨y,sy,ny,add,(norm_test p anc _ _).mpr ⟨y,sy,add⟩,(norm_strict p add).mpr ny⟩

theorem price (r : ReturnsAt K e f o) (sk : SquareValue (Links K) e f κ)
    (nk : ¬ Origin (Links K) κ) (sx : SquareValue (Links K) e f x)
    (nx : ¬ Origin (Links K) x) :
    ∃ ℓ τ, Cell (Links K) e f τ κ ℓ x ∧ SquareValue (Links K) e f τ ∧ ¬ Origin (Links K) τ := by
  obtain ⟨p,_,ab,_⟩ := geometry r
  have cent : NormsCentral (Links K) e f := unit_central ab
  obtain ⟨l,rl,lx,_⟩ := p.divide_right (norm_square_fixed p sx).1 nx (norm_square_fixed p sk).1
  have nl := (factors p lx nk).1
  have sl := square_remove p cent sx nx (ab lx) sk
  obtain ⟨a,sq⟩ := p.product rl rl
  obtain ⟨v,cube⟩ := p.product (product_axis sq) rl
  have nv := p.product_nonzero (p.product_nonzero nl nl sq) nl cube
  have sv := square_product p cent (square_product p cent sl sl sq) sl cube
  obtain ⟨t,_,load,_⟩ := p.divide_right (product_axis cube) nv (norm_square_fixed p sx).1
  exact ⟨l,t,⟨sl,a,v,sq,cube,load,ab lx⟩,square_remove p cent sv nv (ab load) sx,
    (factors p load nx).1⟩

/-- The new energy is both the amount spent and the amount left. At
    fixed κ the next length then doubles and the density must change. -/
theorem doubles (r : ReturnsAt K e f o) (sk : SquareValue (Links K) e f κ)
    (nk : ¬ Origin (Links K) κ) (cell : Cell (Links K) e f τ κ ℓ x) :
    ∃ y l t, Cell (Links K) e f t κ l y ∧ Plus (Links K) e f y y x ∧
      Plus (Links K) e f ℓ ℓ l ∧ NormLess (Links K) e y x ∧
      NormLess (Links K) e ℓ l ∧ τ≠t := by
  obtain ⟨p,anc,ab,_⟩ := geometry r
  obtain ⟨_,_,_,_,_,act⟩ := cell.2
  obtain ⟨nx,nl⟩ := factors p act nk
  have sx := square_remove p (unit_central ab) cell.1 nl (ab act) sk
  obtain ⟨y,sy,ny,add,lt⟩ := halve r sx nx
  obtain ⟨l,t,new,_⟩ := price r sk nk sy ny
  obtain ⟨_,_,_,_,_,act'⟩ := new.2
  have rl := (product_axes act).2
  obtain ⟨d,dbl⟩ := (Seed.moves p.incidence p.moves).sum_exists p.origin rl rl
  obtain ⟨w,m⟩ := p.product (product_axes act').1 rl
  obtain ⟨v,k⟩ := p.product (product_axes act').1 dbl.1
  have eq := p.incidence.single p.moves (p.left_dist dbl m m k) (p.right_dist add m m act)
  have dl := PencilMoves.cancel_factor p.incidence.rays ny (eq ▸ k) act'
  have inc : Plus (Links K) e f ℓ ℓ l := dl ▸ dbl
  have ne := (norm_strict p inc).mpr nl
  refine ⟨y,l,t,new,add,inc,lt,⟨(norm_test p anc _ _).mpr ⟨ℓ,cell.1,inc⟩,ne⟩,?_⟩
  intro same
  subst t
  exact ne (fixed_density r nk cell new).1

/-- A reserve in the positive cone can always be extended if density
    and length may change and we charge one cell per release. -/
theorem renewable (r : ReturnsAt K e f o) (sk : SquareValue (Links K) e f κ)
    (nk : ¬ Origin (Links K) κ) :
    Finances K e f (fun _ x => SquareValue (Links K) e f x ∧ ¬ Origin (Links K) x)
      (fun c => ∃ ℓ τ, Cell (Links K) e f τ κ ℓ c ∧
        SquareValue (Links K) e f τ ∧ ¬ Origin (Links K) τ) := by
  rintro _ x _ _ ⟨sx,nx⟩
  obtain ⟨y,sy,ny,add,_⟩ := halve r sx nx
  exact ⟨sx,fun _ _ _ _ _ => ⟨y,y,⟨sy,ny⟩,add,price r sk nk sy ny⟩⟩

/-- Requiring a common density forbids that extension, even if the
    length and cell energy are recomputed at every stage. -/
theorem fixed_stops (r : ReturnsAt K e f o)
    (cross : ∀ t, SquareValue (Links K) e f t → ¬ ¬ CrossesAt K e f t)
    (sk : SquareValue (Links K) e f κ) (nk : ¬ Origin (Links K) κ)
    (fs : Batch S) (inh : ∃ i, S i) (start : B S x) :
    ¬ Finances K e f B (fun c => ∃ ℓ, Cell (Links K) e f τ κ ℓ c) := by
  intro pay
  obtain ⟨_,_,a,b,sa,nb,k,_⟩ := (reflects (datum_full r.datum)).1 S fs inh
  obtain ⟨_,_,_,_,l,cell⟩ := (pay S x fs inh start).2 a b sa nb k.2.2.2
  obtain ⟨_,_,_,_,_,act⟩ := cell.2
  have p := (geometry r).1
  apply unbounded_length r cross sk nk cell.1 (factors p act nk).2 fs inh start
  intro T z ft it bz
  have h := pay T z ft it bz
  refine ⟨h.1,?_⟩
  intro i j ti nj ij
  obtain ⟨y,v,by',add,w,d⟩ := h.2 i j ti nj ij
  obtain ⟨rfl,rfl⟩ := fixed_density r nk cell d
  exact ⟨y,_,by',add,_,cell.1,act,norm_refl p (product_axes act).2⟩

/-- At any finite horizon the balance, length and density can evolve
    together with the available observations, starting from any one cell.
    Each step retains the old comparisons under every full reply. -/
def History (K : X → X → X → Prop) (e f κ x ℓ τ : X) (S : X → Prop) (n : Nat) : Prop :=
  Nat.rec (motive := fun _ => ((X → Prop) → X → X → X → Prop))
    (fun _ _ _ _ => True)
    (fun _ tail T a b t =>
      (∀ L, FullReply K L → ∀ i j z, T i → T j → T z →
        (Growth.Seen L (Growth.Step K T) i j z ↔ Growth.Seen K T i j z)) ∧
      ∃ i j y l s, T i ∧ ¬ T j ∧ Growth.Seen K (Growth.Step K T) i i j ∧
        Cell (Links K) e f s κ l y ∧ Plus (Links K) e f y y a ∧
        Plus (Links K) e f b b l ∧ NormLess (Links K) e y a ∧
        NormLess (Links K) e b l ∧ t≠s ∧ tail (Growth.Step K T) y l s)
    n S x ℓ τ

theorem histories (r : ReturnsAt K e f o) (sk : SquareValue (Links K) e f κ)
    (nk : ¬ Origin (Links K) κ) (cell : Cell (Links K) e f τ κ ℓ x)
    (fs : Batch S) (inh : ∃ i, S i) (n : Nat) : History K e f κ x ℓ τ S n := by
  induction n generalizing S x ℓ τ with
  | zero => exact True.intro
  | succ n ih =>
    obtain ⟨g,_,every⟩ := reflects (datum_full r.datum)
    obtain ⟨fn,_,i,j,si,nj,k,_⟩ := g S fs inh
    obtain ⟨y,l,t,c,half,dbl,lt,inc,ne⟩ := doubles r sk nk cell
    exact ⟨fun L h => (every L h S fs inh).2.1,i,j,y,l,t,si,nj,k,c,half,dbl,lt,inc,ne,
      ih c fn ⟨i,.inl si⟩⟩

#print axioms History
#print axioms histories
#print axioms halve
#print axioms price
#print axioms doubles
#print axioms renewable
#print axioms fixed_stops
end Concise.NativeIncidenceDiagram.LocalBook.Profile.OrbitPlane.Polar.Reproduction.Paired.ProjectiveBalance.Relational.Selection.State.Release
