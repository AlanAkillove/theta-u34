import LabelMove
namespace Paired.Move
open Part

/-- In a mixed pair write the full side first. -/
abbrev mix : Mode := (true,false)

/-- Going back exactly reverses one local forward step. -/
theorem scan_pre (w : Word) (h : 0 < (scan w).l) :
    ∃ u, 0 < (scan u).r ∧ (scan u).up = w := by
  induction w with
  | nil => contradiction
  | cons p w ih =>
    rw [scan] at h
    simp only [join] at h
    by_cases e : (mark p).l ≤ (scan w).r
    · obtain ⟨u,r,hu⟩ := ih (by omega)
      have a := (scan_step u r).1.2.2
      rw [hu] at a
      refine ⟨p::u,?_,?_⟩
      · simp only [scan,join]; omega
      · simp only [scan,join,if_pos (show (mark p).l < (scan u).r by omega),hu]
    · have hp : p=left := by cases p <;> simp [mark] at e ⊢ <;> omega
      subst p
      simp [mark] at e
      refine ⟨right::w,?_,?_⟩ <;> simp [scan,join,mark,show (scan w).r=0 by omega]

theorem row_pre (w : Word) (h : legal mix w) (pos : 0 < (row mix w).l) :
    ∃ z, legal mix z ∧ 0 < (row mix z).r ∧ (row mix z).up = w := by
  let v := pack w
  change 0 < min (scan v).l (nx v - floorN true v) at pos
  obtain ⟨u,r,hu⟩ := scan_pre v (by omega)
  have flip := (scan_step u r).2
  rw [hu] at flip
  obtain ⟨dx,dy,anc,length⟩ := flip_spec flip
  obtain ⟨inv,_,_,_,g⟩ := pack_spec mix w h
  have ne : w ≠ [] := by intro e; subst w; simp [legal,allowed,nx] at h
  have un : u ≠ [] := by intro eu; subst u; contradiction
  have lo : floorN false v ≤ ny v := (g.resolve_left ne).2
  have same (f : Bool) : floorN f v = floorN f u := by unfold floorN; rw [anc]
  have a := same true
  have b := same false
  obtain ⟨ok,rev⟩ := unpack_spec mix u un (by simp [mix]) (by change floorN true u ≤ nx u ∧ floorN false u ≤ ny u; omega)
  refine ⟨_,ok,?_,?_⟩
  · simp only [row,rev,mix]; omega
  · simp only [row,rev,hu]; exact inv

theorem chain_pre (ws : Pair) (h : OK mix ws) (pos : 0 < (combine mix ws).l) :
    ∃ z, OK mix z ∧ 0 < (combine mix z).r ∧ (combine mix z).up = ws := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    simp only [OK,List.forall_mem_cons] at h
    simp only [combine,join] at pos
    by_cases e : (row mix w).l ≤ (combine mix ws).r
    · obtain ⟨u,ok,r,hu⟩ := ih h.2 (by omega)
      have a := (combine_step _ _ ok r).1.2.2
      rw [hu] at a
      refine ⟨w::u,List.forall_mem_cons.mpr ⟨h.1,ok⟩,?_,?_⟩
      · simp only [combine,join]; omega
      · simp only [combine,join,if_pos (show (row mix w).l < (combine mix u).r by omega),hu]
    · obtain ⟨z,ok,r,hz⟩ := row_pre w h.1 (by omega)
      have a := (row_step _ _ ok r).1.2.1
      rw [hz] at a
      refine ⟨z::ws,List.forall_mem_cons.mpr ⟨ok,h.2⟩,?_,?_⟩
      · simp only [combine,join]; omega
      · simp only [combine,join,if_neg (show ¬ (row mix z).l < (combine mix ws).r by omega),hz]


structure Gain (ws z : Pair) : Prop where
  ok : OK mix z
  eq : shape z = shape ws
  x : mass nx z = mass nx ws+1
  y : mass ny z+1 = mass ny ws
  hole : 0 ∈ ws.map ny → 0 ∈ z.map ny

theorem Gain.keep {ws z : Pair} (g : Gain ws z) (w : Word) (h : legal mix w) :
    Gain (w::ws) (w::z) := by
  refine ⟨List.forall_mem_cons.mpr ⟨h,g.ok⟩,congrArg (w.length :: ·) g.eq,?_,?_,?_⟩
  · change _ + mass nx z = _ + mass nx ws + 1
    rw [g.x,Nat.add_assoc]
  · change _ + mass ny z + 1 = _ + mass ny ws
    rw [Nat.add_assoc,g.y]
  · simp only [List.map_cons,List.mem_cons]
    exact fun e => e.imp_right g.hole

theorem single {w v : Word} {ws : Pair} (ok : OK mix ws) (h : legal mix v)
    (e : v.length=w.length) (x : load (nx v)=load (nx w)+1)
    (y : load (ny v)+1=load (ny w)) : Gain (w::ws) (v::ws) := by
  refine ⟨List.forall_mem_cons.mpr ⟨h,ok⟩,congrArg (· :: shape ws) e,?_,?_,?_⟩
  · simp [mass,x,Nat.add_right_comm]
  · simp [mass,← y,Nat.add_right_comm]
  · have yn : ny w ≠ 0 := by unfold load at y; omega
    simp only [List.map_cons,List.mem_cons,Ne.symm yn,false_or]
    exact fun e => Or.inr e

def live : Pair → Bool
  | [] => false
  | w::ws => decide (0 < (row mix w).l+(row mix w).r) || live ws

def lastStep (go : Sig Word → Word) : Pair → Pair
  | [] => []
  | w::ws => if live ws then w::lastStep go ws else go (row mix w)::ws

abbrev raiseLast := lastStep Sig.up
abbrev lowerLast := lastStep Sig.back

theorem quiet (ws : Pair) (h : live ws = false) :
    (combine mix ws).l=0 ∧ (combine mix ws).r=0 := by
  induction ws with
  | nil => exact ⟨rfl,rfl⟩
  | cons w ws ih =>
    simp [live] at h
    obtain ⟨a,b⟩ := ih h.2
    simp only [combine,join,a,b]
    omega

/-- When all free letters cancel, turn the last surviving local
right mark into a left mark. Its partner also becomes free. -/
theorem last_gain (ws : Pair) (ok : OK mix ws) (l : (combine mix ws).l=0)
    (active : live ws = true) :
    let z := raiseLast ws
    Gain ws z ∧ lowerLast z=ws ∧ live z=true ∧
      (combine mix z).r≤(combine mix ws).r ∧
      (combine mix z).l+(combine mix ws).r=2+(combine mix z).r := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    simp only [OK,List.forall_mem_cons] at ok
    simp only [combine,join] at l
    by_cases ac : live ws = true
    · obtain ⟨g,inv,az,r,b⟩ := ih ok.2 (by omega) ac
      have head : raiseLast (w::ws) = w::raiseLast ws := if_pos ac
      rw [head]
      refine ⟨g.keep w ok.1,?_,?_,?_,?_⟩
      · change lastStep Sig.back (w::raiseLast ws) = _
        rw [lastStep,if_pos az]
        exact congrArg (w::·) inv
      · simp [live,az]
      all_goals simp only [combine,join]; omega
    · have q : live ws = false := by simpa using ac
      obtain ⟨u,v⟩ := quiet ws q
      simp [live,q] at active
      have pos : 0 < (row mix w).r := by omega
      obtain ⟨⟨inv,a,b⟩,h,e,x,y⟩ := row_step _ w ok.1 pos
      have head : raiseLast (w::ws) = (row mix w).up::ws := if_neg ac
      rw [head]
      refine ⟨single ok.2 h e x y,?_,?_,?_,?_⟩
      · change lastStep Sig.back (_::ws) = _
        rw [lastStep,if_neg ac,inv]
      · simp [live,q,a]; omega
      all_goals simp only [combine,join]; omega


/-- A stationary row saturating its one-unit loss. -/
def Rigid (w : Word) :=
  ((ny w=0 ∧ w.length=1) ∨ (ny w=2 ∧
     (w.length=3 ∨ w=[right,both]))) ∧ load (nx w)=0

theorem rigid_row (w : Word) (h : legal mix w) (stop : (row mix w).r=0)
    (eq : load (nx w)+(if ny w=0 then 0 else 1)=load (ny w)) : Rigid w := by
  have x : 0 < nx w := h.1
  have y : ny w ≠ 1 := h.2
  have sz := sizes w
  unfold load at eq
  by_cases hole : ny w = 0
  · rw [if_pos hole] at eq
    exact ⟨.inl ⟨hole,by omega⟩,by unfold load; omega⟩
  rw [if_neg hole] at eq
  have pw : pack w = w := by
    cases w with
    | nil => rfl
    | cons => rw [pack,if_neg (by omega)]
  have bal := scan_balance w
  change min (scan (pack w)).r (ny (pack w)-floorN false (pack w)) = 0 at stop
  rw [pw] at stop
  have clip : ny w ≤ floorN false w := by omega
  have bound : floorN false w ≤ 2 := by unfold floorN; split <;> omega
  have yl : ny w=2 := by omega
  have xl : nx w=1 := by omega
  refine ⟨.inr ⟨yl,?_⟩,by simp [xl,load]⟩
  by_cases three : w.length=3
  · exact .inl three
  right
  have len : w.length=2 := by omega
  -- The only common label must be second, since a first anchor lowers the floor.
  cases w with
  | nil => contradiction
  | cons p v =>
    have first : p=right := by
      cases p with
      | left => have := sizes v; simp [ny] at yl len; omega
      | both => simp [floorN,anchors] at clip; omega
      | right => rfl
    subst p
    have common : ns v=1 := by simp only [ns] at sz; omega
    have tiny : ∀ u : Word, u.length=1 → ns u=1 → u=[both] := by
      intro u hu hn
      cases u with
      | nil => contradiction
      | cons a t =>
        have et : t=[] := by simpa using hu
        subst t
        cases a <;> simp [ns] at hn ⊢
    rw [tiny v (by simpa using len) common]

theorem rigid_all (ws : Pair) (ok : OK mix ws) (dead : live ws=false) :
    mass ny ws ≤ mass nx ws + support (ws.map ny) ∧
    (mass ny ws = mass nx ws + support (ws.map ny) → ∀ w ∈ ws, Rigid w) := by
  induction ws with
  | nil => simp [support,mass]
  | cons w ws ih =>
    simp only [OK,List.forall_mem_cons] at ok
    simp [live] at dead
    obtain ⟨bound,rig⟩ := ih ok.2 dead.2
    have b := row_balance _ w ok.1
    rw [show cost mix (if ny w=0 then 0 else 1) = (if ny w=0 then 0 else 1) by rfl] at b
    have splitS : support ((w::ws).map ny) =
        (if ny w=0 then 0 else 1) + support (ws.map ny) := by
      by_cases e : ny w=0 <;> simp [support,e,Nat.add_comm]
    simp only [splitS]
    simp only [mass,List.map_cons,List.sum_cons,Function.comp_apply] at bound rig ⊢
    simp only [List.map_cons] at splitS
    refine ⟨by omega,fun e => List.forall_mem_cons.mpr
      ⟨rigid_row w ok.1 (by omega) (by omega),rig (by omega)⟩⟩

def replaceTwo (v : Word) : Pair → Pair
  | [] => []
  | w::ws => if w.length=2 then v::ws else w::replaceTwo v ws

theorem two_gain (ws : Pair) (ok : OK mix ws) (dead : live ws=false)
    (rig : ∀ w ∈ ws, Rigid w) (has : 2 ∈ shape ws) :
    let z := replaceTwo [left,left] ws
    Gain ws z ∧ replaceTwo [right,both] z=ws ∧
      (combine mix z).r=0 ∧ (combine mix z).l=1 := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    simp only [OK,List.forall_mem_cons] at ok rig
    simp [live] at dead
    by_cases e : w.length=2
    · have eq : w=[right,both] := by
        rcases rig.1.1 with a|⟨_,b|b⟩
        · omega
        · omega
        · exact b
      subst w
      obtain ⟨l,r⟩ := quiet ws dead.2
      change Gain _ ([left,left]::ws) ∧ _
      refine ⟨single ok.2 ⟨by exact Nat.zero_lt_succ _,by intro h; contradiction⟩ rfl rfl rfl,rfl,?_⟩
      change 0 + ((combine mix ws).r - 1) = 0 ∧ (combine mix ws).l + (1 - (combine mix ws).r) = 1
      omega
    · have h : 2 ∈ shape ws := (List.mem_cons.mp has).resolve_left (Ne.symm e)
      obtain ⟨g,inv,r,l⟩ := ih ok.2 dead.2 rig.2 h
      simp only [replaceTwo,if_neg e,combine,join,inv]
      exact ⟨g.keep w ok.1,trivial,by omega,by omega⟩


/-- There are three triples, with the remaining class a singleton. -/
def Exception (t : List Nat) (j : Nat) : Prop :=
  j=1 ∧ (t.filter (· == 3)).length=3 ∧ ∀ n ∈ t, n=1 ∨ n=3

theorem rigid_shape (ws : Pair) (rig : ∀ w ∈ ws, Rigid w) (no : 2 ∉ shape ws) :
    (∀ n ∈ shape ws, n=1 ∨ n=3) ∧
    ((shape ws).filter (· == 3)).length = support (ws.map ny) ∧ mass nx ws=0 := by
  induction ws with
  | nil => exact ⟨by simp [shape],rfl,rfl⟩
  | cons w ws ih =>
    simp only [List.forall_mem_cons] at rig
    change 2 ∉ w.length :: shape ws at no
    simp only [List.mem_cons,not_or] at no
    obtain ⟨a,b,c⟩ := ih rig.2 no.2
    change (∀ n ∈ w.length :: shape ws, _) ∧
      ((w.length :: shape ws).filter (· == 3)).length = _ ∧ _
    have m : mass nx (w::ws)=0 := by
      change load (nx w) + mass nx ws = 0
      rw [rig.1.2,c]
    rcases rig.1.1 with ⟨y,e⟩ | ⟨y,e|e⟩
    · refine ⟨List.forall_mem_cons.mpr ⟨.inl e,a⟩,?_,m⟩
      simpa [support,e,y] using b
    · refine ⟨List.forall_mem_cons.mpr ⟨.inr e,a⟩,?_,m⟩
      simpa [support,e,y] using b
    · exact False.elim (no.1 (by rw [e]; rfl))

def exchange : Part → Part
  | left => right
  | right => left
  | both => both

def turn (ws : Pair) := ws.map (List.map exchange)

@[simp] theorem turn_twice (ws : Pair) : turn (turn ws)=ws := by
  have e : exchange ∘ exchange = id := by funext p; cases p <;> rfl
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [turn,e] at ih ⊢; exact ih

theorem turn_maps (ws : Pair) :
    shape (turn ws)=shape ws ∧ (turn ws).map nx=ws.map ny ∧ (turn ws).map ny=ws.map nx := by
  have h (w : Word) : nx (w.map exchange)=ny w ∧ ny (w.map exchange)=nx w := by
    induction w with
    | nil => exact ⟨rfl,rfl⟩
    | cons p w ih => cases p <;> simp [exchange,nx,ny,ih]
  induction ws with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons w ws ih =>
    change shape (w.map exchange :: turn ws)=_ ∧ _ ∧ _
    exact ⟨by change (w.map exchange).length :: shape (turn ws) = w.length :: shape ws
              rw [List.length_map,ih.1],
      by change nx (w.map exchange) :: (turn ws).map nx = ny w :: ws.map ny
         rw [(h w).1,ih.2.1],
      by change ny (w.map exchange) :: (turn ws).map ny = nx w :: ws.map nx
         rw [(h w).2,ih.2.2]⟩

theorem turned {ws : Pair} {t : List Nat} {a b : Nat} (h : Fits t ws a b) :
    Fits t (turn ws) b a := by
  obtain ⟨e,x,y⟩ := turn_maps ws
  rw [Fits,e,x,y]
  exact ⟨h.1,h.2.2,h.2.1⟩

theorem mode_turn (ws : Pair) : mode (turn ws) = ((mode ws).2,(mode ws).1) := by
  obtain ⟨_,x,y⟩ := turn_maps ws
  simp [mode,x,y]

theorem mix_left {ws : Pair} (h : OK mix ws) : full (ws.map nx)=true := by
  have n : 0 ∉ ws.map nx := by
    intro e
    obtain ⟨w,hw,z⟩ := List.mem_map.mp e
    have p : 0 < nx w := (h w hw).1
    omega
  simp [full,n]

theorem Gain.mixed {ws z : Pair} (g : Gain ws z) (h : mode ws=mix) : mode z=mix := by
  have hole : 0 ∈ ws.map ny := by
    have e : full (ws.map ny)=false := congrArg Prod.snd h
    simpa [full] using e
  exact Prod.ext (mix_left g.ok) (show full (z.map ny)=false by simp [full,g.hole hole])

theorem Gain.target {t : List Nat} {j : Nat} {ws z : Pair} (g : Gain ws z)
    (four : t.length=4) (src : Fits t ws j (j+2)) (m : mode ws=mix) :
    Fits t z (j+1) (j+1) := by
  have h := (fit_iff _ _ _ _ four src.1).mp src
  rw [m] at h
  rw [fit_iff _ _ _ _ four (g.eq.trans src.1),g.mixed m]
  exact ⟨g.ok,by have := g.x; omega,by have := g.y; omega⟩

theorem excess (ws : Pair) (ok : OK mix ws) :
    (combine mix ws).r + mass nx ws ≤ (combine mix ws).l + mass ny ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    simp only [OK,List.forall_mem_cons] at ok
    have a := ih ok.2
    have b : (row mix w).r + load (nx w) ≤ (row mix w).l + load (ny w) := by
      obtain ⟨_,_,x,y,g⟩ := pack_spec mix w ok.1
      rcases g with rfl | hg
      · exact Nat.le_refl _
      have := scan_balance (pack w)
      have lim : floorN mix.1 (pack w) ≤ floorN mix.2 (pack w) := by
        simp [floorN]; split <;> omega
      simp only [row] at *
      change floorN true (pack w) ≤ floorN false (pack w) at lim
      change floorN true (pack w) ≤ nx (pack w) ∧ floorN false (pack w) ≤ ny (pack w) at hg
      omega
    simp only [combine,join,mass,List.map_cons,List.sum_cons,Function.comp_apply] at a ⊢
    omega


abbrev revMix : Mode := (false,true)

/-- The original rule is retained unless the pair is mixed. In the
reverse orientation use a backward arrow. Its images have a free R in
full-first coordinates, so the opposite direction may use r=0. -/
def paired (ws : Pair) : Option Pair :=
  if mode ws = revMix then
    let v := (combine mix (turn ws)).back
    if mode v = mix then some (turn v) else none
  else if mode ws = mix ∧ (combine mix ws).r=0 then
    if live ws then some (turn (raiseLast ws))
    else if 2 ∈ shape ws then some (turn (replaceTwo [left,left] ws)) else none
  else tryMove ws

def recover (z : Pair) : Pair :=
  if mode z=revMix then
    let v := turn z
    if 0 < (combine mix v).r then turn (combine mix v).up
    else if (combine mix v).l=1 then replaceTwo [right,both] v
    else lowerLast v
  else undo z

def Cert (t : List Nat) (j : Nat) (ws : Pair) (out : Option Pair) : Prop :=
  match out with
  | some z => Fits t z (j+1) (j+1) ∧ recover z = ws
  | none => Exception t j ∨
      (0 ∉ t ∧ 1 ∉ t ∧ support (ws.map nx)=3)

theorem rescue (t : List Nat) (four : t.length=4) (j : Nat) (ws : Pair)
    (src : Fits t ws j (j+2)) (m : mode ws=mix)
    (z : (combine mix ws).r=0) : Cert t j ws (paired ws) := by
  have blocked : ¬ Ready ws := by unfold Ready; rw [m,z]; omega
  obtain ⟨_,alt⟩ := remaining t four j ws src blocked
  rw [m] at alt
  obtain ⟨_,q,_,l⟩ := alt.resolve_left (by omega)
  obtain ⟨ok,x,y⟩ := (fit_iff _ _ _ _ four src.1).mp src
  rw [m] at ok x y
  rw [paired,if_neg (by rw [m]; intro h; contradiction),if_pos ⟨m,z⟩]
  have dest {v : Pair} (g : Gain ws v) : mode (turn v)=revMix := by
    rw [mode_turn,g.mixed m]
  split
  next e =>
    obtain ⟨g,inv,_,r,a⟩ := last_gain ws ok l e
    refine ⟨turned (g.target four src m),?_⟩
    simp only [recover,if_pos (dest g),turn_twice]
    rw [if_neg (by omega),if_neg (by omega)]
    exact inv
  next e =>
    have dead : live ws=false := by simpa using e
    simp [bit] at x y
    have rig := (rigid_all ws ok dead).2 (by omega)
    split
    next two =>
      obtain ⟨g,inv,r,a⟩ := two_gain ws ok dead rig two
      refine ⟨turned (g.target four src m),?_⟩
      simp only [recover,if_pos (dest g),turn_twice]
      rw [if_neg (by omega),if_pos a]
      exact inv
    next no =>
      obtain ⟨sizes,three,zero⟩ := rigid_shape ws rig no
      rw [← src.1]
      exact Or.inl ⟨by omega,three.trans q,sizes⟩

/-- A single change can lose at most one occupied class. -/
theorem drop_one (f : Mode) (v : Pair) :
    support (v.map ny) ≤ support ((combine f v).up.map ny)+1 := by
  induction v with
  | nil => exact Nat.zero_le _
  | cons w ws ih =>
    unfold support at *
    simp only [combine,join]
    split <;> simp only [List.map_cons,List.filter_cons] <;>
      (repeat' split) <;> (try simp only [List.length_cons]) <;> omega

theorem back_route (t : List Nat) (four : t.length=4) (j : Nat) (ws : Pair)
    (src : Fits t ws j (j+2)) (m : mode ws=revMix) :
    Cert t j ws (paired ws) := by
  have src' := turned src
  have mt : mode (turn ws)=mix := by rw [mode_turn,m]
  obtain ⟨ok,x,y⟩ := (fit_iff _ _ _ _ four src'.1).mp src'
  rw [mt] at ok x y
  simp [bit] at x y
  have b := excess _ ok
  obtain ⟨v,h,r,e⟩ := chain_pre _ ok (by omega)
  obtain ⟨⟨inv,_,_⟩,_,sh,g,d,_,pop⟩ := combine_step _ _ h r
  rw [e] at inv sh g d pop
  have shapeV := sh.symm.trans src'.1
  simp only [paired,if_pos m,inv]
  split
  next f =>
    have tgt : Fits t v (j+1) (j+1) := by
      rw [fit_iff _ _ _ _ four shapeV,f]
      simp [bit]
      exact ⟨h,by omega,by omega⟩
    have mm : mode (turn v)=revMix := by rw [mode_turn,f]
    refine ⟨turned tgt,?_⟩
    simp only [recover,if_pos mm,turn_twice,if_pos r,e]
  next f =>
    have fy : full (v.map ny)=true := by
      by_cases g : full (v.map ny)=false
      · exact False.elim (f (Prod.ext (mix_left h) g))
      · simpa using g
    have all : ∀ w ∈ v, 2 ≤ ny w := by
      have n : 0 ∉ v.map ny := by simpa [full] using fy
      intro w hw
      have nz : ny w ≠ 0 := fun e => n (List.mem_map.mpr ⟨w,hw,e⟩)
      have nn : ny w ≠ 1 := (h w hw).2
      omega
    have big (i : Nat) (hi : i ∈ t) : 2 ≤ i := by
      rw [← shapeV] at hi
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hi
      have := sizes w
      have := all w hw
      omega
    have len : v.length=4 := by simpa [← shapeV,shape] using four
    have n : support (v.map ny)=4 := by rw [(full_support _).mp fy,List.length_map,len]
    have dd := drop_one mix v
    rw [e,(turn_maps ws).2.2] at dd
    have le : support (ws.map nx) ≤ 4 := by
      have lenw : ws.length=4 := by simpa [← src.1,shape] using four
      simpa [support,lenw] using List.length_filter_le (fun n : Nat => n != 0) (ws.map nx)
    have nz : full (ws.map nx) = false := congrArg Prod.fst m
    have ne : support (ws.map nx) ≠ 4 := by
      have lenw : ws.length=4 := by simpa [← src.1,shape] using four
      intro he
      have yes := (full_support (ws.map nx)).mpr (by rw [List.length_map,lenw,he])
      rw [yes] at nz
      contradiction
    exact Or.inr ⟨fun hh => by have := big 0 hh; omega,
      fun hh => by have := big 1 hh; omega,by omega⟩



theorem paired_spec (t : List Nat) (four : t.length=4) (j : Nat) (ws : Pair)
    (src : Fits t ws j (j+2)) : Cert t j ws (paired ws) := by
  by_cases rev : mode ws=revMix
  · exact back_route _ four _ _ src rev
  by_cases bad : mode ws=mix ∧ (combine mix ws).r=0
  · exact rescue _ four _ _ src bad.1 bad.2
  rw [paired,if_neg rev,if_neg bad,tryMove]
  split
  next good =>
    obtain ⟨tgt,inv⟩ := move_spec t four j ws src good
    exact ⟨tgt,by rwa [recover,if_neg (by rw [good.2]; exact rev)]⟩
  next fail =>
    obtain ⟨ne,a|b⟩ := remaining t four j ws src fail
    · have len : ws.length=4 := by simpa [← src.1,shape] using four
      have fx : full (ws.map nx)=false := by
        have h := full_support (ws.map nx)
        rw [List.length_map,len] at h
        by_cases e : full (ws.map nx)=true
        · have := h.mp e; omega
        · simpa using e
      have fy : full (ws.map ny)=false := by
        by_cases e : full (ws.map ny)=true
        · exact False.elim (rev (Prod.ext fx e))
        · simpa using e
      refine Or.inr ⟨ne,?_,a.1⟩
      intro one
      rw [← src.1] at one
      obtain ⟨w,hw,eq⟩ := List.mem_map.mp one
      have h := ((fit_iff _ _ _ _ four src.1).mp src).1 w hw
      simp [legal,allowed,mode,fx,fy] at h
      have := sizes w
      omega
    · have len : ws.length=4 := by simpa [← src.1,shape] using four
      have fy : full (ws.map ny)=false := by
        have h := full_support (ws.map ny)
        rw [List.length_map,len] at h
        by_cases e : full (ws.map ny)=true
        · have := h.mp e; omega
        · simpa using e
      have m : mode ws=mix := Prod.ext b.1 fy
      rw [m] at b
      exact False.elim (bad ⟨m,b.2.2.1⟩)

theorem paired_inverse {t : List Nat} (four : t.length=4) {j : Nat} {ws z : Pair}
    (src : Fits t ws j (j+2)) (e : paired ws=some z) :
    Fits t z (j+1) (j+1) ∧ recover z=ws := by
  have h := paired_spec _ four _ _ src
  rw [e] at h
  exact h

/-- The short-class case needs no fractions and no coefficient inequality. -/
theorem short_injection {t : List Nat} (four : t.length=4) {j : Nat} {ws : Pair}
    (small : 0 ∈ t ∨ 1 ∈ t) (ne : ¬Exception t j)
    (src : Fits t ws j (j+2)) :
    ∃ z, paired ws=some z ∧ Fits t z (j+1) (j+1) ∧ recover z=ws := by
  have h := paired_spec _ four _ _ src
  cases e : paired ws with
  | some z => exact ⟨z,rfl,paired_inverse four src e⟩
  | none =>
    rw [e,Cert] at h
    obtain ⟨n,m,_⟩ := h.resolve_left ne
    exact False.elim (small.elim n m)



/-- When X misses its last class, give it only the first label.
The unique singleton on X identifies the transferred label. -/
def fill : Word → Word
  | right::w => if nx w=0 then left::w else right::w
  | w => w

def emptyAgain : Word → Word
  | left::w => if nx w=0 then right::w else left::w
  | w => w

def Safe (f : Bool) (ws : Pair) : Prop :=
  ∀ w ∈ ws, nx w=0 → (if f then 2 else 3) ≤ ny w

instance (f : Bool) (ws : Pair) : Decidable (Safe f ws) := by
  unfold Safe
  infer_instance

theorem fill_rows (f : Bool) (ws : Pair) (ok : OK (false,f) ws) (safe : Safe f ws) :
    let z := ws.map fill
    z.map emptyAgain = ws ∧ shape z = shape ws ∧ OK (true,f) z ∧
    mass nx z = mass nx ws ∧ mass ny z + ws.length = mass ny ws + support (ws.map nx) ∧
    support (z.map ny)=support (ws.map ny) := by
  induction ws with
  | nil => simp [shape,OK,support]
  | cons w ws ih =>
    simp only [OK,Safe,List.forall_mem_cons] at ok safe
    obtain ⟨inv,sh,h,x,y,s⟩ := ih ok.2 safe.2
    have ne : nx w ≠ 1 := ok.1.1
    have hw := ok.1.2
    have localStep : emptyAgain (fill w)=w ∧ (fill w).length=w.length ∧
        legal (true,f) (fill w) ∧ load (nx (fill w))=load (nx w) ∧
        load (ny (fill w)) + 1 = load (ny w)+(if nx w=0 then 0 else 1) ∧
        (ny (fill w)=0 ↔ ny w=0) := by
      have sw := safe.1
      cases w with
      | nil => cases f <;> simp [nx,ny] at sw
      | cons p v =>
        by_cases z : nx v=0 <;> cases p <;> cases f <;>
          simp [nx,ny,legal,allowed,fill,emptyAgain,load,z] at ne hw sw ⊢ <;> omega
    obtain ⟨a,b,c,d,e,g⟩ := localStep
    refine ⟨congrArg₂' a inv,congrArg₂' b sh,List.forall_mem_cons.mpr ⟨c,h⟩,?_,?_,?_⟩
    · change load (nx (fill w)) + mass nx (ws.map fill) = load (nx w) + mass nx ws
      rw [d,x]
    · have su : support ((w::ws).map nx) = (if nx w=0 then 0 else 1) + support (ws.map nx) := by
        by_cases n : nx w=0 <;> simp [support,n,Nat.add_comm]
      rw [su]
      change load (ny (fill w)) + mass ny (ws.map fill) + (ws.length+1) =
        load (ny w) + mass ny ws + _
      omega
    · unfold support at s ⊢
      by_cases n : ny w=0
      · simpa [n,g.mpr n] using s
      · simpa [n,mt g.mp n] using s
where
  congrArg₂' {α : Type} {a b : α} {l r : List α} (e : a=b) (q : l=r) : a::l=b::r := by
    rw [e,q]

theorem fill_spec {t : List Nat} {ws : Pair} {j : Nat} (four : t.length=4)
    (src : Fits t ws j (j+2)) (three : support (ws.map nx)=3)
    (safe : Safe (mode ws).2 ws) :
    Fits t (ws.map fill) (j+1) (j+1) ∧ (ws.map fill).map emptyAgain = ws := by
  have len : ws.length=4 := by simpa [shape,← src.1] using four
  have m : (mode ws).1=false := by
    have h := full_support (ws.map nx)
    rw [List.length_map,len,three] at h
    simpa [mode] using h
  obtain ⟨ok,x,y⟩ := (fit_iff _ _ _ _ four src.1).mp src
  have mo : mode ws = (false,(mode ws).2) := Prod.ext m rfl
  rw [mo] at ok
  obtain ⟨inv,sh,h,a,b,s⟩ := fill_rows _ _ ok safe
  have f : full ((ws.map fill).map nx)=true := by
    have n : 0 ∉ (ws.map fill).map nx := by
      intro e
      obtain ⟨w,hw,z⟩ := List.mem_map.mp e
      have := show 0 < nx w from (h w hw).1
      omega
    simpa [full] using n
  have g : full ((ws.map fill).map ny)=full (ws.map ny) := by
    rw [Bool.eq_iff_iff,full_support,full_support,s]
    simp
  have eq : mode (ws.map fill)=(true,(mode ws).2) := Prod.ext f g
  rw [fit_iff _ _ _ _ four (sh.trans src.1),eq]
  rw [m] at x
  simp [bit] at x
  exact ⟨⟨h,by simp [bit,a,x],by change mass ny (ws.map fill) + bit (mode ws).2 = _; omega⟩,inv⟩



/-- Testing this single predecessor detects every occupied target.
There is no traversal of the source or target sets. -/
def used (z : Pair) := paired (recover z) == some z

def attempt (ws : Pair) : Option Pair :=
  match paired ws with
  | some z => some z
  | none =>
    if support (ws.map nx)=3 ∧ Safe (mode ws).2 ws ∧ used (ws.map fill)=false
    then some (ws.map fill) else none

def inverse (z : Pair) := if used z then recover z else z.map emptyAgain

theorem attempt_spec {t : List Nat} (four : t.length=4) {j : Nat} {ws z : Pair}
    (src : Fits t ws j (j+2)) (out : attempt ws=some z) :
    Fits t z (j+1) (j+1) ∧ inverse z=ws := by
  unfold attempt at out
  cases e : paired ws with
  | some v =>
    rw [e] at out
    cases out
    obtain ⟨tgt,inv⟩ := paired_inverse four src e
    have u : used z=true := by simp [used,inv,e]
    exact ⟨tgt,by simp [inverse,u,inv]⟩
  | none =>
    rw [e] at out
    change (if support (ws.map nx)=3 ∧ Safe (mode ws).2 ws ∧ used (ws.map fill)=false then some (ws.map fill) else none) = some z at out
    split at out
    next h =>
      cases out
      obtain ⟨tgt,inv⟩ := fill_spec four src h.1 h.2.1
      exact ⟨tgt,by simp [inverse,h.2.2,inv]⟩
    next => contradiction

theorem final_gap {t : List Nat} (four : t.length=4) {j : Nat} {ws : Pair}
    (src : Fits t ws j (j+2)) (ne : ¬ Exception t j) (miss : attempt ws=none) :
    0 ∉ t ∧ 1 ∉ t ∧ support (ws.map nx)=3 ∧
      (¬ Safe (mode ws).2 ws ∨ used (ws.map fill)=true) := by
  have h := paired_spec t four j ws src
  unfold attempt at miss
  cases e : paired ws with
  | some => rw [e] at miss; contradiction
  | none =>
    rw [e,Cert] at h
    obtain ⟨a,b,c⟩ := h.resolve_left ne
    rw [e] at miss
    refine ⟨a,b,c,?_⟩
    by_cases safe : Safe (mode ws).2 ws
    · right
      by_cases u : used (ws.map fill)=false
      · simp [c,safe,u] at miss
      · simpa using u
    · exact .inl safe

#print axioms paired_spec
#print axioms paired_inverse
#print axioms short_injection
#print axioms attempt_spec
#print axioms final_gap
end Paired.Move
