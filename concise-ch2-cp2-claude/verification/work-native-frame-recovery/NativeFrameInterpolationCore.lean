import NativeCodeSolution

/-! Cubes with equal values at distinct points give the relation
(a+b)² = ab. At complementary arguments c=k-a and d=k-b this
relation forces a+b=k for any positive mark k. All computations
use the radial operations. -/
set_option genInjectivity false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
namespace Concise.NativeIncidenceDiagram.LocalBook.Profile.Cubic
open NativeIncidencePlane (Origin Radial Plus Times Opposite Power)
open PencilMoves (product_axis cancel_factor)
variable {X : Type} {Q : X → X → Prop} {e f i x y z a b c d u v w k s t j : X}

theorem crossed (h : Three Q e f i) (ab : Plus Q e f a b u) (cd : Plus Q e f c d v)
    (ac : Plus Q e f a c s) (bd : Plus Q e f b d t) (uv : Plus Q e f u v w) :
    Plus Q e f s t w := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,bv⟩ := p.sum_exists ho ((p.vertical ho).mpr ab).axes.2.1 cd.1
  have cs := p.regroup r pr h.no_box cd (p.commute ho bd) (p.commute ho bv)
  have ax := p.regroup r pr h.no_box ab bv uv
  exact p.commute ho (p.regroup r pr h.no_box (p.commute ho cs) (p.commute ho ac) (p.commute ho ax))

theorem steps (h : Three Q e f i) (pow : Power Q e f x 3 z) :
    ∃ w, Times Q e f x x w ∧ Times Q e f w x z := by
  obtain ⟨_,p,r,t,_⟩ := h.ground
  obtain ⟨_,⟨_,⟨_,⟨rx,rfl⟩,start⟩,square⟩,last⟩ := pow
  exact ⟨_,(p.full_rays r t).single start (p.one_times rx) ▸ square,last⟩


theorem defective (h : Three Q e f i) (pa : Power Q e f a 3 z) (pb : Power Q e f b 3 z)
    (ne : a≠b) (sum : Plus Q e f a b s) (ab : Times Q e f a b w) : Times Q e f s s w := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  obtain ⟨_,aa,a3⟩ := steps h pa
  obtain ⟨_,bb,b3⟩ := steps h pb
  have ra := ((p.vertical ho).mpr sum).axes.1
  have rb := ((p.vertical ho).mpr sum).axes.2.1
  obtain ⟨_,sa⟩ := p.product_exists r pr ra sum.1
  obtain ⟨_,sb⟩ := p.product_exists r pr rb sum.1
  have sa' := p.left_dist r pr h.no_box sum aa ab sa
  have sb' := p.left_dist r pr h.no_box sum (h.drawing_comm ab) bb sb
  obtain ⟨D,d1⟩ := p.sum_exists ho (product_axis sa) (product_axis bb)
  have d2 := p.regroup r pr h.no_box sa' sb' d1
  have hz : Origin Q D := by
    intro v hit
    obtain ⟨_,asm'⟩ := p.product_exists r pr ra (product_axis sb)
    obtain ⟨_,bsm⟩ := p.product_exists r pr rb (product_axis sa)
    obtain ⟨_,abs⟩ := p.product_exists r pr (product_axis ab) sum.1
    have eq := (p.mul_assoc r pr h.no_box ab sb abs asm').symm.trans
      (p.mul_assoc r pr h.no_box (h.drawing_comm ab) sa abs bsm)
    obtain ⟨_,ad⟩ := p.product_exists r pr ra d1.1
    obtain ⟨_,bd⟩ := p.product_exists r pr rb d1.1
    have aD := p.left_dist r pr h.no_box d2 (h.drawing_comm a3) asm' ad
    have bD := p.left_dist r pr h.no_box d1 bsm (h.drawing_comm b3) bd
    have ev := p.single ho (p.commute ho aD) (eq.symm ▸ bD)
    exact ne (p.right_cancel r pr h.no_box (fun h0 => h0 v hit) (ev ▸ ad) bd)
  have out := p.regroup r pr h.no_box d1 (p.commute ho sb') (p.commute ho (p.plus_zero (product_axis ab) hz))
  obtain ⟨_,ss⟩ := p.product_exists r pr sum.1 sum.1
  exact p.single ho (p.left_dist r pr h.no_box sum (h.drawing_comm sa) (h.drawing_comm sb) ss) out ▸ ss

theorem shift_product (h : Three Q e f i) (ua : Plus Q e f u j a) (vb : Plus Q e f v j b)
    (kb : Plus Q e f u b k) (uv : Times Q e f u v x) (ab : Times Q e f a b y)
    (dk : Times Q e f j k z) : Plus Q e f x z y := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have ru := ((p.vertical ho).mpr ua).axes.1
  have rj := ((p.vertical ho).mpr ua).axes.2.1
  obtain ⟨_,ub⟩ := p.product_exists r pr ru vb.1
  obtain ⟨_,ud⟩ := p.product_exists r pr ru rj
  obtain ⟨_,db⟩ := p.product_exists r pr rj vb.1
  have pre := p.left_dist r pr h.no_box vb uv ud ub
  have last := p.right_dist r pr h.no_box ua ub db ab
  have terms := p.left_dist r pr h.no_box kb (h.drawing_comm ud) db dk
  exact p.regroup r pr h.no_box pre terms last

theorem complement (h : Three Q e f i) (ac : Plus Q e f a c k) (bd : Plus Q e f b d k)
    (mk : PositiveMark Q e f k) (ne : a≠b)
    (pa : Power Q e f a 3 z) (pb : Power Q e f b 3 z)
    (pc : Power Q e f c 3 w) (pd : Power Q e f d 3 w) : Plus Q e f a b k := by
  obtain ⟨_,p,r,pr,_⟩ := h.ground
  obtain ⟨_,ho⟩ := r.origin
  have ra := ((p.vertical ho).mpr ac).axes.1
  have rc := ((p.vertical ho).mpr ac).axes.2.1
  have rb := ((p.vertical ho).mpr bd).axes.1
  have rd := ((p.vertical ho).mpr bd).axes.2.1
  have dc : d ≠ c := by
    intro eq
    exact ne (p.cancel ho (p.commute ho ac) (p.commute ho (eq ▸ bd)))
  obtain ⟨δ,cδ⟩ := p.solve ho rc rb
  have rδ := ((p.vertical ho).mpr cδ).axes.2.1
  have dδ : Plus Q e f d δ a := by
    obtain ⟨_,m⟩ := p.sum_exists ho rd rδ
    have tmp := p.regroup r pr h.no_box cδ (p.commute ho m) bd
    exact p.cancel ho tmp (p.commute ho ac) ▸ m
  obtain ⟨s,ab⟩ := p.sum_exists ho ra rb
  obtain ⟨t,dc'⟩ := p.sum_exists ho rd rc
  obtain ⟨_,kk⟩ := p.sum_exists ho mk.axis mk.axis
  obtain ⟨_,dd⟩ := p.sum_exists ho rδ rδ
  have st := crossed h ac bd ab (p.commute ho dc') kk
  have tdd := crossed h dδ cδ dc' dd ab
  obtain ⟨_,pab⟩ := p.product_exists r pr ra rb
  obtain ⟨_,pdc⟩ := p.product_exists r pr rd rc
  have ss := defective h pa pb ne ab pab
  have tt := defective h pd pc dc dc' pdc
  obtain ⟨_,r1⟩ := p.product_exists r pr rδ mk.axis
  obtain ⟨_,r4⟩ := p.product_exists r pr dd.1 kk.1
  have first := shift_product h dδ cδ (p.commute ho bd) pdc pab r1
  have second := shift_product h tdd tdd (p.commute ho st) tt ss r4
  have eq := p.cancel ho first second
  rcases p.origin_split r rδ with hz|nz
  · obtain rfl := p.single ho cδ (p.plus_zero rc hz)
    exact ac
  · obtain ⟨_,k4s⟩ := p.sum_exists ho kk.1 kk.1
    obtain ⟨_,r2⟩ := p.product_exists r pr rδ kk.1
    obtain ⟨_,pr4⟩ := p.product_exists r pr rδ k4s.1
    have same := p.single ho (p.right_dist r pr h.no_box dd r2 r2 r4) (p.left_dist r pr h.no_box k4s r2 r2 pr4)
    have bad := cancel_factor (p.full_rays r pr) nz (eq.trans same ▸ r1) pr4
    obtain ⟨_,three⟩ := p.sum_exists ho mk.axis kk.1
    have sum := p.regroup r pr h.no_box kk three k4s
    have zero := p.cancel ho (bad.symm ▸ sum) (p.plus_zero mk.axis ho)
    exact False.elim (h.mark_nonzero (h.mark_sum mk (h.mark_sum mk mk kk) three) (zero.symm ▸ ho))

#print axioms crossed
#print axioms steps
#print axioms defective
#print axioms shift_product
#print axioms complement
end Concise.NativeIncidenceDiagram.LocalBook.Profile.Cubic
