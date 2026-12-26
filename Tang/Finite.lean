module

public import Tang.Coverage

-- SPDX-License-Identifier: Apache-2.0
-- Adapted and split from Root.lean for Lean 4.37.1. See NOTICE.
@[expose] public section


section
/- # Optional compact generation of interpolation witnesses -/

section
/- # A compact reconstruction of candidate interpolation nodes -/

open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real

namespace Tang.CurveData
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord Tang.FiniteRow Tang.Domain
open scoped ComplexConjugate

/- Only untrusted starting guesses are generated in this section.
   The angular, radial and energy tests all run on their expanded values. -/

noncomputable def Q : ℕ := 10^13

/-- A fixed continued fraction for the initial grid guess. -/
noncomputable def cotGuess (x : ℕ) :=
  let y := x*x
  let a := 17*Q-y/(19*Q)
  let b := 15*Q-y/a
  let c := 13*Q-y/b
  let d := 11*Q-y/c
  let e := 9*Q-y/d
  let f := 7*Q-y/e
  let g := 5*Q-y/f
  let h := 3*Q-y/g
  Q-y/h

noncomputable def rootGuess (c n : ℕ) :=
  let j := 2*n*Chord.W
  let y := c*c+j*j
  let u := max c j
  let a := (u+y/u)/2
  let b := (a+y/a)/2
  let d := (b+y/b)/2
  let f := (d+y/d)/2
  let g := (f+y/f)/2
  (c+g)/(2*n)

noncomputable def point (e N K a b i : ℕ) : Coord :=
  let x := a*i
  let y := cotGuess x
  let d := Chord.W*x*(x*x+y*y)
  let c := if b = Chord.W then (K*y+x/2)/x else
    (K*y*(Chord.W*x*x+b*y*y)+d/2)/d
  ⟨c,rootGuess c N,rootGuess c e⟩

noncomputable def points (e N K a b : ℕ) : ℕ → ℕ → List Coord
  | 0,_ => []
  | k+1,i => point e N K a b i :: points e N K a b k (i-1)

/-- Reconstruct the real-axis and angular cut coordinates. -/
noncomputable def reGrid (v : ℕ) := v*10^12/8192*10^18
noncomputable def angGrid (v : ℕ) := v*78125000*10^18

noncomputable def cell (z : ℕ) : Tile :=
  ⟨reGrid (z%5000),reGrid (z/5000%5000),angGrid (z/25000000%12500),angGrid (z/312500000000)⟩

end Tang.CurveData
end

section
/- # Candidate reconstruction of the two support coefficients -/

open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real

namespace Tang.CurveData
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord Tang.FiniteRow Tang.Domain
open scoped ComplexConjugate

structure Geometry where
  A : ℕ
  F : ℕ
  C : ℕ
  X : ℕ
  Y : ℕ
  U : ℕ

noncomputable def geometry (e N j u : ℕ) (fix : Bool) : Geometry :=
  let m := mOneLow e
  let a := scaled 14900
  let t := drain e N j u fix
  let b := m-a
  let c := endMax e N+a-2*m
  let x := b-t
  let y := lPlus N j u+t-(penalty e N j u fix+m+b)
  let v := uMax e N j u+a+2*t-2*m
  ⟨a,b,c,x,y,v⟩

structure Seed where
  left : ℕ
  right : ℕ
  root : ℕ

/-- Solve the simultaneous quadratic stationarity equations to guess
two nonnegative controls and an intercept. All rounding is provisional. -/
noncomputable def both (P : Geometry) (J r s t : ℕ) : Seed :=
  let A := P.A
  let C := P.C
  let F := P.F
  let X := P.X
  let Y := P.Y
  let det := A*C-F*F
  let v := P.U*det+2*F*X*Y-(C*X*X+A*Y*Y)
  let w := J*det+2*F*s*t-(C*(r+s)^2+A*t*t+2*F*r*t)
  let h := sd2 (qd v (max 1 w))
  let l := (C*X*M+(C*r+F*t)*h-(F*Y*M+C*s*h))/det
  let b := (A*Y*M+F*s*h-(F*X*M+(A*t+F*r)*h))/det
  ⟨min (100*M) l,min M b,h⟩

noncomputable def rightOnly (P : Geometry) (J t : ℕ) : Seed :=
  let v := P.U*P.C-P.Y*P.Y
  let w := J*P.C-t*t
  let h := sd2 (qd v (max (10^14*P.C) w))
  ⟨0,min M ((P.Y*M-t*h)/P.C),h⟩

noncomputable def leftOnly (P : Geometry) (J r s : ℕ) : Seed :=
  let v := P.U*P.A-P.X*P.X
  let w := J*P.A-(r+s)^2
  let h := sd2 (qd v (max (10^14*P.A) w))
  ⟨min (100*M) ((P.X*M+r*h-s*h)/P.A),0,h⟩

noncomputable def intercept (P : Geometry) (z : Seed) (J : ℕ) :=
  let l := z.left
  let b := z.right
  if l = 100*M ∨ b = M then
    let y := (P.U*M^2+P.A*l*l+P.C*b*b+2*P.F*l*b-2*(P.X*l+P.Y*b)*M)/M^2
    max 1 (sd2 (md J y)/2)
  else max 1 (md J z.root/2)

end Tang.CurveData
end

section
/- # Decoding a compact interval, including its controls -/

open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real

namespace Tang.CurveData
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord Tang.FiniteRow Tang.Domain
open scoped ComplexConjugate

noncomputable def slack (e N d : ℕ) (B : Tile) (P : Geometry) :=
  let v := mu (mu B.H inverseSize) (P.U+N+100)
  let u := Choice.drop e B
  let x := d-u
  if v ≤ md x x then 0 else u+su2 v-d

noncomputable def proposal (e N d : ℕ) (B : Tile) (key : ℕ) : Probe :=
  if key = 0 then ⟨false,0,0,0,0,0,0⟩ else
  let x := key-1
  let fix := decide (x%2=1)
  let j := x/2%8
  let i := x/16%7
  let m := x/112%3
  let u := x/336*10^23
  let h := B.h+(B.H-B.h)*i/6
  let J := md inverseSize h
  let a := md (B.e e) (h-B.h)
  let r := d+a-B.m e
  let s := B.m e-(d+a)
  let t := B.z e+a-B.m e
  let P := geometry e N j u fix
  let z := if m = 0 then both P J r s t else
    if m = 1 then rightOnly P J t else leftOnly P J r s
  ⟨fix,j,u,z.left,z.right,intercept P z J,slack e N d B P⟩

noncomputable def gain (e N d : ℕ) (B : Tile) (key : ℕ) : Climb :=
  let A := proposal e N d B key
  ⟨A,if key = 0 then 0 else M-(A.bill e N N B d+N-1)/N⟩

noncomputable def runs (e N d : ℕ) (B : Tile) (K a b : ℕ) : ℕ → ℕ → ℕ → List Batch
  | 0,_,_ => []
  | m+1,z,i =>
    if z = 0 then [] else
    let v := z%10^11
    let k := v%29
    ⟨proposal e N d B (v/29),points e N K a b k i⟩ ::
      runs e N d B K a b m (z/10^11) (i-k)

noncomputable def frame (e N d : ℕ) (B : Tile) (z : ℕ) : Panel :=
  let K := z%10^11
  let a := z/10^11%10^13
  let b := z/10^24%10^9
  let c := z/10^33%10^10
  ⟨gain e N d B c,runs e N d B K a b 50 (z/10^43) (N/2)⟩

noncomputable def step (e N d : ℕ) (B : Tile) (z : ℕ) : Step :=
  ⟨frame e N d B (z/10^31),z/10%10^15*10^16,z/10^16%10^15*10^16⟩

noncomputable def plainFrame (e N d : ℕ) (B : Tile) (z : ℕ) : Panel :=
  frame e N d B (z/10)

noncomputable def terminal (e N d : ℕ) (B : Tile) (z : ℕ) : Terminal :=
  ⟨frame e N d B (z/10^9),⟨z/10%10,z/100%10^7⟩⟩

end Tang.CurveData
end

section
/- # Checking each reconstructed witness before use -/

open Set MeasureTheory MeasureTheory.Measure Metric Filter Topology Polynomial Erdos1044
open scoped Real

namespace Tang.CurveData
open Tang.Path Tang.Mellin Tang.FP Tang.Pass Tang.Node Tang.Span Tang.Chord Tang.FiniteRow Tang.Domain
open scoped ComplexConjugate

noncomputable def verify (e N : ℕ) (B : Tile) (G : ℕ) : ℕ → List ℕ → Bool
  | d,[] => B.reject e d
  | d,z::s =>
    if z%10 = 0 then
      let U := step e N d B z
      U.check e N G d B && verify e N B G (U.out e N G B) s
    else if z%10 = 1 then
      let T := plainFrame e N d B z
      plainCheck T e N G d B && verify e N B G (plainOut T e N G B) s
    else (terminal e N d B z).check e N G d B

noncomputable def curveCheck (e N : ℕ) (B : Tile) (v G : ℕ) (s : List ℕ) : Bool :=
  contacts e N v G B && verify e N B G (B.initialBound e G) s

variable {e n N G d : ℕ} {B : Tile} {s : List ℕ} {p : ℂ[X]} {F g : ℂ → ℂ}

theorem verifySound (D : Tang.Mirror.Data n p F g) (I : Band e n N)
    (r : Here n g (B.box e)) (i : ‖Mirror.initial g‖ ≤ R G)
    (f : Floor n g (B.box e) (R d)) (k : 1/10^7 < kappa n g)
    (h : verify e N B G d s = true) : False := by
  induction s generalizing d with
  | nil => exact Domain.reject D.S I r f h
  | cons z s ih =>
    rw [verify] at h
    split at h
    · rw [Bool.and_eq_true] at h
      exact ih ((step e N d B z).apply D I r i f h.1) h.2
    split at h
    · rw [Bool.and_eq_true] at h
      exact ih (FiniteRow.plain D I r i f h.1) h.2
    exact (terminal e N d B z).finish D I r i f k h

theorem curved (v G : ℕ) (s : List ℕ) (h : curveCheck e N B v G s = true) : Certified e N B := by
  intro n p F g D I H k
  rw [curveCheck,Bool.and_eq_true] at h
  have i := contactBound D.S I H h.1
  exact verifySound D I H i (start (I.ready B) H (I.firstFloor D.S H i)) k h.2

end Tang.CurveData
end
end

section
namespace Tang.CurveData
open Tang.Domain
/- Repeated contact witnesses for intervals with the same top angle. -/
noncomputable def gateData0 : ℕ × ℕ := (0x496da16bd200b40fd8c676f97,0xdb6e21383dc335530dd27c12d)
noncomputable def gateData1 : ℕ × ℕ := (0x496da02b98d6ffe90bba4f6f5,0xdb6ede16d184b9a2380a1063a)
noncomputable def gateData2 : ℕ × ℕ := (0x496d9dab1b64179a8e283d30a,0xdb7057e03fd274cefbabe0da0)
noncomputable def gateData3 : ℕ × ℕ := (0x496d98a9f3ff639a5beb6c08e,0xdb734ba43adef7d38511141d7)
noncomputable def gateData4 : ℕ × ℕ := (0x496d8ea6f327c73439fcf70ac,0xdb7933f0cbc26d4467fdc736c)
noncomputable def gateData5 : ℕ × ℕ := (0x496d7a9e28b04bf7c37e522c6,0xdb85079d5dc95fb053d40883c)
noncomputable def gateData6 : ℕ × ℕ := (0x496d52816c1855b8e4cfdba8c,0xdb9cbb4c77a8a3bbc11c52808)
noncomputable def gateData7 : ℕ × ℕ := (0x496d021b2fde1738e76d81831,0xdbcc54448d1abbc89a5bce016)
noncomputable def gateData8 : ℕ × ℕ := (0x496d2a55c74cf60a8f5a870fd,0xdbb47f7de121fb92d95f8e1d0)
noncomputable def gateData9 : ℕ × ℕ := (0x496c8911507647a8fda06636a,0xdc1436d78adbb6efc3f35e494)
noncomputable def gateData10 : ℕ × ℕ := (0x496cc5a72eca367031bd0915d,0xdbf032b030102a044ed9bdbd9)
noncomputable def gateData11 : ℕ × ℕ := (0x496c0f7f6bce74d14d87d9816,0xdc5cb16072239e0fa014ae47a)
noncomputable def gateData12 : ℕ × ℕ := (0x496ce3e568bf7a4bff5d84fd5,0xdbde3ec6fa6bb3312e6cc15aa)
noncomputable def gateData13 : ℕ × ℕ := (0x496c4c5970e653f836cd77029,0xdc3860fc34f4da21e86af2328)
noncomputable def gateData14 : ℕ × ℕ := (0x496b95645e497286bddb0b4b5,0xdca5c5f41c09812499310e5a9)
noncomputable def gateData15 : ℕ × ℕ := (0x496b1abeff37904df3e96a223,0xdcef76b26ba7a39a32d9ecfe5)
noncomputable def gateData16 : ℕ × ℕ := (0x4b73686c85d7f2ff9e0969c82,0xde178f9276ba3c2a5df5b4f58)
noncomputable def gateData17 : ℕ × ℕ := (0x4b7178e27e096128a80b3ed1e,0xdf406e5eeab265ba8c8f04fb2)
noncomputable def gateData18 : ℕ × ℕ := (0x4d768429faaff988215518001,0xe288109bebab42bf8fb04e608)
noncomputable def gateData19 : ℕ × ℕ := (0x4f77466f9c1bbcd2502917d87,0xe8b219cffa261296b3862c41f)
noncomputable def gateData20 : ℕ × ℕ := (0x4b77d129c2d0983bbe157e6aa,0xdcbf11442b7129e600afa4248)
noncomputable def gateData21 : ℕ × ℕ := (0x4b77ce675f5333ef5c067cbae,0xdcc0a8f01bf4d5af84f7247fa)
noncomputable def gateData22 : ℕ × ℕ := (0x4b77c8e26de200ecac680cf8b,0xdcc3d87af8807a05de93b66c3)
noncomputable def gateData23 : ℕ × ℕ := (0x4b77bdd7e114d84e262e33e47,0xdcca385cc14f1ffa5d24e5974)
noncomputable def gateData24 : ℕ × ℕ := (0x4b77a7c01f4443d9a4a3e352a,0xdcd6fb51a0b4d86914fc606f7)
noncomputable def gateData25 : ℕ × ℕ := (0x4b777b85f65d67cb38c07f3d6,0xdcf08e091df5a962c3f4a55f2)
noncomputable def gateData26 : ℕ × ℕ := (0x4b7722e6ebf8611e876668d9d,0xdd23e6f3aea82f7124528f002)
noncomputable def gateData27 : ℕ × ℕ := (0x4b769d8cf54aeb7bbb2de2b87,0xdd716e31caeb0211efe1be11c)
noncomputable def gateData28 : ℕ × ℕ := (0x4b7617b1238fd1d10efb33e9c,0xddbf932a5b62f2e00873a21f7)
noncomputable def gateData29 : ℕ × ℕ := (0x4b750a6f77cde7997484c4250,0xde5dbefc5d8742f06268c2a01)
noncomputable def gateData30 : ℕ × ℕ := (0x4b72e9a39e7771a3be2c5187f,0xdfa1dd90dd6224ee521f27d30)
noncomputable def gateData31 : ℕ × ℕ := (0x4d7b01f4148eb1cb0734e7c62,0xe0ee9bd24d827b72888773e82)
noncomputable def gateData32 : ℕ × ℕ := (0x4d7527aea342c25014f247da5,0xe47d28fcc6719790ac39a589e)
noncomputable def gateData33 : ℕ × ℕ := (0x517f47089d0d8019743d0598e,0xeb4288b7b66f92aec953ca21e)
noncomputable def gateData34 : ℕ × ℕ := (0x4b77ce51af5306ab571130241,0xdda56be7d044534aa7f5a8302)
noncomputable def gateData35 : ℕ × ℕ := (0x4b77c6e49968ca684111e9fd6,0xdda9b9a2c4f479fd43c026c42)
noncomputable def gateData36 : ℕ × ℕ := (0x4b77b809691371766505f3ad9,0xddb2567051174799458bf89a8)
noncomputable def gateData37 : ℕ × ℕ := (0x4b779a4ef54a5b5fec7aceb5a,0xddc3956c3df8c6e005b5d93c0)
noncomputable def gateData38 : ℕ × ℕ := (0x4b775ec9b861fd321634f8ed5,0xdde628f9c833778d58e20148c)
noncomputable def gateData39 : ℕ × ℕ := (0x4b76e77da1d3507ca39f62209,0xde2ba6ffbf37a372e69be852c)
noncomputable def gateData40 : ℕ × ℕ := (0x4b75f7dcbe9f3eeb0ef27e915,0xdeb8036b80cc221d33814a37c)
noncomputable def gateData41 : ℕ × ℕ := (0x4b74eea86d3520398d73b14d6,0xdf5492c580986c2e35abaada6)
noncomputable def gateData42 : ℕ × ℕ := (0x4d7e17266973c0cc88b5cd568,0xdfee3b945bedfb8b6d2d71f4d)
noncomputable def gateData43 : ℕ × ℕ := (0x4d7c0211ca0bf5122462d9435,0xe126c05c3f1f97e1ccb3a747a)
noncomputable def gateData44 : ℕ × ℕ := (0x4f7f4d5c7ad8342350dbab4f0,0xe55ee7834aacfeac011815aea)
noncomputable def gateData45 : ℕ × ℕ := (0x517d7b03ad8ee378091e15809,0xed0c353690d28dea66cff0e53)
noncomputable def gateData46 : ℕ × ℕ := (0x1135cd0e8bf70968a47b5e0cf7960e71ca1bc1,0xde918510e3a16dc7c557eaf7c)
noncomputable def gateData47 : ℕ × ℕ := (0x1135cb4d32c016cadd640f34fc035d9f32ac5f,0xde95ffb9164ece82c3c4d294e)
noncomputable def gateData48 : ℕ × ℕ := (0x1135c7ca493113db812124398aafd3eca54285,0xde9ef665fddb8b24dda358b6f)
noncomputable def gateData49 : ℕ × ℕ := (0x1135c0c399523e2042864824a30c9fe9e23d73,0xdeb0e934218f8dfa824134b71)
noncomputable def gateData50 : ℕ × ℕ := (0x1135b2b2c4a808ba3e028bad6f85f6bc8a4585,0xded4e4b439063a15243a07680)
noncomputable def gateData51 : ℕ × ℕ := (0x11359683383f1f76c1a36ccecd11fc99eb5998,0xdf1d33d8bbe7d800ec07fa6a6)
noncomputable def gateData52 : ℕ × ℕ := (0x11355dec1654790fb7e50e6595d55926769a38,0xdfaf376ee150fc5a18d4b4da4)
noncomputable def gateData53 : ℕ × ℕ := (0x11351f54ceca59a5ddd9d5994f2dbda24656ce,0xe05206522a3d39727597226b7)
noncomputable def gateData54 : ℕ × ℕ := (0x1134e0606bdb2f765c69b22ac85089996b8776,0xe0f7300edd3ab1a6900a66d71)
noncomputable def gateData55 : ℕ × ℕ := (0x11346159d6ab9d8ad610d62e50a597836daff0,0xe248d3fe46217c3dc50e7200c)
noncomputable def gateData56 : ℕ × ℕ := (0x11a6aed1785e72726b7b23225caff9e16e2657,0xe6be85f59f8b1792b87d544e7)
noncomputable def gateData57 : ℕ × ℕ := (0x128bc446e78258af3f7eb18111626824754f4d,0xeee1a1bca1e5f179444c5ee41)
noncomputable def gateData58 : ℕ × ℕ := (0x1135cb257cd4bd9901d1d9a893e11654b7e124,0xdf30c6bc28b914bed479d635b)
noncomputable def gateData59 : ℕ × ℕ := (0x1135c7770f3e6211db75bb8685c8bea0c213e6,0xdf3a33162b43ec49f8259da88)
noncomputable def gateData60 : ℕ × ℕ := (0x1135c0195b8bb72f7a29071ffc0cff02381ae0,0xdf4d118a53fbb2beb9336b4bb)
noncomputable def gateData61 : ℕ × ℕ := (0x1135b15a901bdcdaad446d5f9a8c6383aa07ac,0xdf72e586fd39fea41e6318fde)
noncomputable def gateData62 : ℕ × ℕ := (0x113593cf59639f328266b84db0c7738904225f,0xdfbeea7138dab37b90ce8baa4)
noncomputable def gateData63 : ℕ × ℕ := (0x11355881ed54bc52f0dda4b92eb9af950d66e9,0xe0586d1a841b565599f65521b)
noncomputable def gateData64 : ℕ × ℕ := (0x113516f082570db84018e1a09305ebcb6cf424,0xe10399d613267596a82d51c34)
noncomputable def gateData65 : ℕ × ℕ := (0x1134d5039bb59738c83ef1bd72047c23aae876,0xe1b142cdfbdfc2cc49168c9dd)
noncomputable def gateData66 : ℕ × ℕ := (0x11a843eb8a871cb65993b4e8716146be3010fc,0xe3090273bebea0290c4b34578)
noncomputable def gateData67 : ℕ × ℕ := (0x121a807ab0038a5773afea3d44df0bc24deb53,0xe7ae719c641dbd137ccccf858)
noncomputable def gateData68 : ℕ × ℕ := (0x128b7a6e6e326fca782db7ef1147b17ecb8c05,0xf0269883f0f7327fe7c5ddc8d)
noncomputable def gateData69 : ℕ × ℕ := (0x3d248554aad506f30c76594cbf7d9bb560c5df5b3b4fe49041,0xdfc334e4d3656d4ebf4d9dc0d)
noncomputable def gateData70 : ℕ × ℕ := (0x3d2477b0e94feb7ff71e026c2006ebb33b020fda92b4924dbd,0xdfcd0f33cbf48db6f9191b619)
noncomputable def gateData71 : ℕ × ℕ := (0x3d245c66746c7519da689aaca7971d486cfab2175f21b6b98b,0xdfe0c9db30972a1bb183a495d)
noncomputable def gateData72 : ℕ × ℕ := (0x3d2425c5bc364b9659e42643947fb335532f5f16e34fb42cc9,0xe0085764d4695ab9f7f6e7bac)
noncomputable def gateData73 : ℕ × ℕ := (0x3d23b854d95738472a52c9af5f5de060ea02db26f80a01c21c,0xe057d40d494e46bc37ae7ded6)
noncomputable def gateData74 : ℕ × ℕ := (0x3ebec7f0adf07e47864e874c74e87722c2ea48093d3e96860e,0xe0f5756338f74b71e04bf4df0)
noncomputable def gateData75 : ℕ × ℕ := (0x3ebdd67e918a38be545d69c96e681a3e9f1c27f954e16ecbac,0xe1a2d4b41cd98114b0ded17f1)
noncomputable def gateData76 : ℕ × ℕ := (0x3ebce3d5427b580dbdc2a5a5900f9e487fd54b038599e48284,0xe252a9d061b951e9230ec2ab6)
noncomputable def gateData77 : ℕ × ℕ := (0x3ebafac6605c2819ef5169589e50b0e63ef44ca437e2313d11,0xe3b9f8376b76b8bc844c93ed7)
noncomputable def gateData78 : ℕ × ℕ := (0x40508ffabfd7587c2d619bb11c0cac2fe03865ef9a81a6f063,0xe887d8e60a4ff99ef2ef82a09)
noncomputable def gateData79 : ℕ × ℕ := (0x437d8a44fb01ddb0943fd97d90546fa10b308c9abf2efc18e4,0xf14fa428b204dceb4f2279217)
noncomputable def gateData80 : ℕ × ℕ := (0xdef05118f8e9febe939449aef74af132dab270159b31aeccc5c239f412808c,0xe03c09310ee2a8d24565786de)
noncomputable def gateData81 : ℕ × ℕ := (0xdef01f27a49bf1e65f8c51bd9a849898320f5b0b46ae50da8e19afdaf4bac5,0xe045f37b40b698500bf3a3ce9)
noncomputable def gateData82 : ℕ × ℕ := (0xdeefbb3af5bfdb01f8b3291a3a5fea370c22564bf324c428a08702ed8ff1d9,0xe059ce009103c4157f713f6b8)
noncomputable def gateData83 : ℕ × ℕ := (0xdeeef33966fd2882c2401d725e9ac1c008e8392ad8ef4386841cc680ff4238,0xe0819ae344a96db16d05a764e)
noncomputable def gateData84 : ℕ × ℕ := (0xdeed6294c3904222932ae804f7d8fc2a25d962ecb2106ebffb5de65a7c95e8,0xe0d194ad4f2944556b7c10445)
noncomputable def gateData85 : ℕ × ℕ := (0xdeea3ebf4120b53d2b4a22d82b14843f83c19b18cf431cbb1f9e053e15d991,0xe1730d8c136246dcd009f1f59)
noncomputable def gateData86 : ℕ × ℕ := (0xdee6c68ccc5142c6de351281058b94d5e46950504b38ee83618cc866d80c65,0xe2270fdac3717df6186448925)
noncomputable def gateData87 : ℕ × ℕ := (0xdee34a1bfc830bdd109c861dfdd7e6f8f2aad3cc22ae0ffaa8dffb7dbb9efe,0xe2dda3588d76509688a6738ae)
noncomputable def gateData88 : ℕ × ℕ := (0xdedc442d59eab85f86c7901b88b58fea3cbd6eaf4ba2a96bf3bf680577eeeb,0xe452c47062c5d0132e3d30bfb)
noncomputable def gateData89 : ℕ × ℕ := (0xe47c61ce95922e7440b730b71bc281fc28c03b8d5f016849e19054a114431d,0xe943de077a55a16273e970de5)
noncomputable def gateData90 : ℕ × ℕ := (0xefc33936de7156b63f3a95fcd0d8394f1c3ebce39eb2214f7cfb43d82bf543,0xf24b05d1f55f4caa9bb0d6d4d)
noncomputable def gateData91 : ℕ × ℕ := (0x3180994b7f5711e88350bc1fc79aba592666ab1f7b72755e55df2e305cec67a4ec75266c35e,0xe09a3cefb7bc42872f7035642)
noncomputable def gateData92 : ℕ × ℕ := (0x31808de44d4775688079eafdb3cb9a98b356e88d7011f08a180244f39b7ef2de2c1fe408ec8,0xe0a47355bbc47b9e6455bebe4)
noncomputable def gateData93 : ℕ × ℕ := (0x31807713b8e9619540da0090f1ab478bf591c09730a583cd7ad061f4faefc2dcb02dfd51709,0xe0b8e646c09204b55b5d39ff6)
noncomputable def gateData94 : ℕ × ℕ := (0x31804969c9c86d7368124db00b99fe9fa883b8a573b5c65b127cb4f18b461881dae0c05c683,0xe0e1e4d2034598fc67cee041f)
noncomputable def gateData95 : ℕ × ℕ := (0x317fedf2a664fecb0c4ff43773c641a1df5c8e2e2de168918091765bc532faba01ee98fe93f,0xe1344538f6435da092961201b)
noncomputable def gateData96 : ℕ × ℕ := (0x317f3675e992ed153da206f5511886d0d99c18ae2aca1da955cdc161eab12f1358da9b75981,0xe1da98bb786744d812b580bd4)
noncomputable def gateData97 : ℕ × ℕ := (0x317e6bc147fd998b58f99c8a51dbf5c66c12b06acbd90a29574cfa1c886f9eab9c8d90a5bf2,0xe29407244de1bed09faf8222d)
noncomputable def gateData98 : ℕ × ℕ := (0x317da01f24ae4be576775a21fa9f4aab8902a5561bbb4dd0b177418cd09494f3d639b76c9c6,0xe3501dab69d3252b1f1e96367)
noncomputable def gateData99 : ℕ × ℕ := (0x32c0fac79624691b90432288e42ac86d99a5e1256697c34a0e7e2032fb2b7957b3eb42b5d2e,0xe4ca9f809a82fd4e34d072280)
noncomputable def gateData100 : ℕ × ℕ := (0x3400a08ad1a98df16368d0cd75ea161716443a0cbd0ab468265680392c35e432feed18a6b1f,0xe9daa60625fa4380fb4189474)
noncomputable def gateData101 : ℕ × ℕ := (0x353c65d86315d30cef051a21a36d50e54cb93e151159851014666f1bcbee8e0cd7d2d149fa9,0xf31afcc62f765e2028052d6d5)
noncomputable def gateData102 : ℕ × ℕ := (0xafddf32f2a4492a04329cc0204f8e4eba4a43fa51532b693db9e49bdd84a89170770f0df0413d96a8d1f192,0xe0f0b0a5e915ea51e6d973ce5)
noncomputable def gateData103 : ℕ × ℕ := (0xafdda05a579292b5f8d18eb49d00a6dc103ff762a66cf7406096418ee7843025a081b1ccf0dc9843bc620ef,0xe1059d98fa2fc4bf2e5114cda)
noncomputable def gateData104 : ℕ × ℕ := (0xafdcfa91f732d58bb23e71fe4fa9e337410e637c3d7dd8b6d7a090dc34abba2bcd6e87ebe932aaf8e0d2498,0xe12f90d3090b6ccba6d6e7bbf)
noncomputable def gateData105 : ℕ × ℕ := (0xafdbae85ae36608ae17d86dc875bd65259ec470f3f7624bc0cf9f0d16d7653e40f1a11993c755bd749403e4,0xe183dd484e6021c4a5f144aca)
noncomputable def gateData106 : ℕ × ℕ := (0xafd9147a068b28b1a28fe35acb4d54910b4b14f9f97d59747452ebc152123eb3b97a2a6c7e29b6fe1b11f99,0xe22e13daaaaadeee6db179784)
noncomputable def gateData107 : ℕ × ℕ := (0xafd634c76bbc25d68b5b551b1066dd0d267bab593e65217c7f8b27326590d08c95cfbe429cec29000976dae,0xe2ebda23d27154719220a84b0)
noncomputable def gateData108 : ℕ × ℕ := (0xb455c4b1ed3afa9fbe324b2e117999837833579bcc496c0c76144c5e2946332e3730a9306bd4b338c7d192b,0xe3a9d663a11133464b7e324a7)
noncomputable def gateData109 : ℕ × ℕ := (0xb44ff977c1f1d8f7155c2710dff5af062f088a356a2063360282b5e77d25e6b4b3241854d57676accbe13f7,0xe527e4388c71735c3fe001dbf)
noncomputable def gateData110 : ℕ × ℕ := (0xb8bf2b927715dd29af2dd21ed8795ff9dc13e0f813d12f9cb303ac64dc51c16e978df1ad66ca553c5a82eab,0xea4ee2ab93017caac1064413b)
noncomputable def gateData111 : ℕ × ℕ := (0xc1a2fd7e3154677783126a137061a3859d32da5b3c70d69ff7b0908577aa64b9478e4b233d3b77a89c23d38,0xf3be0625a98469540102111a9)
noncomputable def gateData112 : ℕ × ℕ := (0x270ce13eb5b45a1f1637da1362532fb5dbe7b19aeb485a52f3af21031a71cb78da6994842d475a441e1e2def0399518a4137,0xe12dba1bc51659e584aac7a78)
noncomputable def gateData113 : ℕ × ℕ := (0x270cce8a1c3c009f34cd332a9cfdf39ae182a3df3b81c40a2d1118e269201a974a72ef49111ae3cc7d94164da69f075d88d9,0xe143082d9d542dcf41f548fe8)
noncomputable def gateData114 : ℕ × ℕ := (0x270ca91a2b4be70a676155db25e02be9b0944843f09a40f1cfd49e2b27ec5703ff94def9bd0a6a2cc113dd9090956df11a40,0xe16dbe2f30b193313681e2394)
noncomputable def gateData115 : ℕ × ℕ := (0x270c5e1f2e72c931e51619f0179d6675db10b8922c0a74371455a544cbedebf8cf62c5b6fc9475aa7868f61440fc462786d2,0xe1c392602734056d8d0239967)
noncomputable def gateData116 : ℕ × ℕ := (0x270bc7bbacdf9f010776f8dc70ec8f881970e968c6a260a1654c873a3a438c14b3fb222cd6c612cd54d7cb41c371ba1deb8d,0xe270e143ca2efc3e9a1a9cc51)
noncomputable def gateData117 : ℕ × ℕ := (0x280b77c105d405f0832c99c3c33bd963ffa648bfac0c7c128827f51fa5c7049d91c5220b7ef1afded32e032ef1359353a0a0,0xe32ee79237168d110b88b11ea)
noncomputable def gateData118 : ℕ × ℕ := (0x280ad15d3b1b592e56bb5a3527e4ad822c5c50b2152e021249492df6ddc85dcd8b121df0debfe090a90bc5382f1844d3aacd,0xe3ed68c671fd586b900e34538)
noncomputable def gateData119 : ℕ × ℕ := (0x28098270a73b1b0e1d210bb9a78b06b57c83566d96cd89be5693130abb96b4c2ee4e1b02542b422a542127373f1383fc3d34,0xe5729ebcef037df1e620514c1)
noncomputable def gateData120 : ℕ × ℕ := (0x29057fe6117e02111a69cbebdf489e1152ae28327a7dd79609289a2242e40a462fa9e0ac7c6e128a6229f0496f484fc3a011,0xeaac150884f21d0c3580ab3c7)
noncomputable def gateData121 : ℕ × ℕ := (0x2afeb3a4b95b81dd22d2a037bc1df7e7ac0fb9b7f0e049a54d52dfb58ad7f632fb4c700a60fba1c68d3bc65baae2b71113a8,0xf43cda65b8b07e6fea2878c3f)
noncomputable def gateData122 : ℕ × ℕ := (0x2cf5f2ef9e0fe32a524a9a471b50e4d46b28cec18c830aea16edc25c5e4c48321f514bab84eb730a2699dcca595311783377,0x1015a772df888d56ecc78d9a33)
noncomputable def gateData123 : ℕ × ℕ := (0x8abc0c623f588a4c4c1841a91f4bf140c04f2ba5b2aef11f6458f7374a8476d875954e623cc09b117a4e4ca2705d794c806e1e8b5abfb688,0xe15e9fab54a7d5c23df0ae78a)
noncomputable def gateData124 : ℕ × ℕ := (0x8abbc90afd37b9aac7509d0e07848ac3d0bcfc2ad7386ad50ac26868f54f5f90a3091c9a69bcbd7e3c6947a34739a81ad1e62164f6ebb0b3,0xe1743b363474052ac896013f9)
noncomputable def gateData125 : ℕ × ℕ := (0x8abb4244c19532a74aad98b3a768a83b944209a950df609a766fd3f5686081bc1a0f3e02051b06614e1497ebe9bed837e84db2e7af7c5eaf,0xe19f8c9935b3014766a75deba)
noncomputable def gateData126 : ℕ × ℕ := (0x8aba3458efbb832519cf455ad442e945f4f015fbe436d1d0b8289189175af1fcc982021d57d88556442ed88633cc77ef516486d3192ce00e,0xe1f6994e69dc03efb3931d6b2)
noncomputable def gateData127 : ℕ × ℕ := (0x8e46c5cb98a35a82e668a61ed6ca22569edeff509877dc7e0e436baea9a2044f4c3b9d60d18b942aa67fb8e7ea0e3dc83a6659f764e0c8fe,0xe2a3b4ce9f36ef7b708faa104)
noncomputable def gateData128 : ℕ × ℕ := (0x8e447130923e8a908f3505abaea918161bd12e954c5a821b96daa255eb0e5b0fc5d9ddcd49d8c8d6f77464823412dfb460d6d92868ebb61f,0xe3624f3e70e0f19885cec3db2)
noncomputable def gateData129 : ℕ × ℕ := (0x8e421a21ee2ba2ed87ec75e4ffa754368e396885218659595864de84984edc034b42168f394def2aee5774276c8c598354324b5e56515661,0xe42399431bd5a8ef28e4d3661)
noncomputable def gateData130 : ℕ × ℕ := (0x8e3d647784154beb6e950b9d98a0aa36792fd344f2aa7d1054cbceb30685c0c54604ba2d8ba3b7f81bf2d690f134541e96d3ea49d13ace44,0xe5ae85e7630db90c7b4cd6c27)
noncomputable def gateData131 : ℕ × ℕ := (0x91c45211a83b750d589102d984fba31c9fe22fd6329118fa43dd731150fb55016440fd9f2ea383ddf71247c780da9ac13de6cd0bc9efdc02,0xe849d4927feca5524a27571e0)
noncomputable def gateData132 : ℕ × ℕ := (0x91bc6e925b50a25f982668365155195ece2466bf488766ca64f99392bc3ed3d444439b284a5940bafce26f670dba72189ca18a7940ed710f,0xeaf6d513cc32183c30271e6c0)
noncomputable def gateData133 : ℕ × ℕ := (0x953dcd06fe92e659ffab281ea6728831caa95c0f4ecb657cf4860f16f073c4fcb6b7719d25db8538b27a68726f8646a73fcbcebfc7678958,0xefa7e7a291796350553bc5e99)
noncomputable def gateData134 : ℕ × ℕ := (0x98bee6406b99a99d707a510e86840e0243f40282d754f315292f5cff1b5037679ac5a3b9fe2fa70020d9dca7a89599b32bab0558f315cb1b,0xf4a2bfd71f4c05ccd38bba111)
noncomputable def gateData135 : ℕ × ℕ := (0xa349564d661c6261e04ea49e48e020d9c27c6e070aac344c26b1bb248da26068ab9151e6e1dd2aac69ffd7018f7c2567628233ab816a9d14,0x101eba50f37d9509e7f12fa27c)
noncomputable def gateData136 : ℕ × ℕ := (0x1ece2574d5b434432e3ee6928fb64b8d1bc0e5112554d8d08d0a174c8ce8a3baa1cbc76bf5b12aaae6cf44c2df15e29be7100dc7e569fe40ec17200986a33,0xe185ff10d5c4cd8c0d1cf9ed6)
noncomputable def gateData137 : ℕ × ℕ := (0x1ece16589cd4bdde8d6149735045af2691385d14c46f44ea9bd0ff1a890ad6d804ad86d551b421d5c49f759c174db87e7c539054bad532a4c3bec2d91ca85,0xe19bd8ca81bcf6c617268a018)
noncomputable def gateData138 : ℕ × ℕ := (0x1ecdf81af1fe0ee2d2e8bd67c09b414bef2158766442fee85fa0055ebcd747ea3dd779e780ff6a6ad2159050528ebb5b80d79a5bdff343d83e17bcd6e5bfc,0xe1c7a6e5573351cd97c7834a4)
noncomputable def gateData139 : ℕ × ℕ := (0x1f97f1987af1c7ab3b6c4599ad8faba7c53976ea142095f61bdc6bfaff7f6a2aad657e83aebab66cc2ceea518c05e38523ad6ce939445bf5c7d941ebdff16,0xe21df91806961307454b9f734)
noncomputable def gateData140 : ℕ × ℕ := (0x1f9778573d152d729b65d479eb1285bea3885686f7f44602308e501ce42949ea7c64dd2a0d21adb6606bca17aaf6c85a9a8d81589fb590d5de7a20464e41c,0xe2caf1678928af7abae333068)
noncomputable def gateData141 : ℕ × ℕ := (0x1f96f2745c665e3ea5adb68f32546156edf1a578f68557c7f972eda8618c59fd00bd043a4047d8446aa3bb3d3c0cbb7299bea7db7a5e5240ed6ae31cceb9f,0xe38bbea23f56e70ed41145662)
noncomputable def gateData142 : ℕ × ℕ := (0x1f966c07322e2ab939928849c6a0cac2231bbcd734a5a36e93b364b24768f122138fbc31759e73cae8a2a9680520c0f1655e565caf3f91859d4a5dc3c3608,0xe44f4504697bba06b7011f933)
noncomputable def gateData143 : ℕ × ℕ := (0x1f955d82c657eb01cf50f325579eb22a64ecdc7e0a342e26715247e4b019f0919e5af3c4ab8796b610bc46b4f8cbf71888a10bee07808ef3aa9597f67a487,0xe5dec86dbfc7a9dc34e7b4743)
noncomputable def gateData144 : ℕ × ℕ := (0x205dd6267c5b58c396569dbd0286172c39ac40caf401db0a60873215a382f0551e0c2b049b2ba3ee241c32f3385314b3071900a0cc6701a6867fe62eb0c61,0xe87dce0885988a466fee5f25e)
noncomputable def gateData145 : ℕ × ℕ := (0x205c1118ece6d42035cd2c39a6cc47b352ea5ee8be81fe6f76031b19b37a61066e21b67bd47ff51c076cef7e6cdafe277f51d51108e6957b0642b47778faa,0xeb3314f761891534b4314d099)
noncomputable def gateData146 : ℕ × ℕ := (0x21234a5591dde6a53360d37bb522604d6194cce81c1a073c4f61884045ae81e5ace21c038dc18de29b6d48b44ddfb28fce2afd1e104ff859d39bb1b431504,0xefee910aabb23cfad54708004)
noncomputable def gateData147 : ℕ × ℕ := (0x21ea73e3ee0fcfb01f253bc67785a959f0b9a691cb0985547fb2f9675ce0b38f23b76f988334c9f94db08fe4a14b33265458a56d3e672726ac49d1d220f06,0xf4f4fd2887b46c45558528db1)
noncomputable def gateData148 : ℕ × ℕ := (0x24418982dbe5b8f3c6051bda2bdb0ab981729e1498109bb2235521c9c8f60287fa077a71a6cd79f45f248c624715c879f699169cce12a873cc73e1ed57280,0x1025beac071e658a55f1a40ff7)
noncomputable def gateData149 : ℕ × ℕ := (0x8e4ab7ff1cbb2e70017593c81461130c444092b3a47c0b47408dbfa44d5bbd6e7a21c187260de7f3d2da900d9d5809d39160b11308acc071,0xe1a0a110a83395325e8ba9b2d)
noncomputable def gateData150 : ℕ × ℕ := (0x8e4a738f3aa5e8ebf8d4f9889cf929522e3cb476c3115747d1e9dd79f323c35d9b414e7f3fd3f9c1f6a41d543874fafd94d1996e7910a08f,0xe1b6105114001503e5269b6a9)
noncomputable def gateData151 : ℕ × ℕ := (0x8e49ea98a2fde59a739756b0b4a5a8bc2d488218b5b572d49f210c3e59852d1093290292372c407f29aebcbf7907a77403c4e53e6b1f2e13,0xe1e108573391b97cf5d831804)
noncomputable def gateData152 : ℕ × ℕ := (0x8e48d84fadf4b66ba741856af7d2afb5ebd85f5ac3a7dcf6de290bb545a8be3a4338cdaa0781fcb623297425f18e59b09a3e9b173bf83667,0xe2375f29a0285c0959d71cded)
noncomputable def gateData153 : ℕ × ℕ := (0x8e46b24ae0d5342a19c10429dbef2ff9a0899bd4ea735b71f795eb0f3d97003d1994362a7118ab1c0ef7c6b82a830b702c57a44366c71126,0xe2e5ad86e665d478ae6b02f16)
noncomputable def gateData154 : ℕ × ℕ := (0x8e4453018c5746ac3e49f98d92a791dc2134f5319802797e297b248b949065700bd64c20c8fcde5d8521d6dda26f3f2bde6e25988ee9e252,0xe3a7f911c6303ca4d656b862d)
noncomputable def gateData155 : ℕ × ℕ := (0x8e41f14cc212e95f8875d092fd6c0e8375e696ca4d4e26a6be139953dfd8632b3f83ce7643de5cdc5f6321b83a4266337b92fdb2f67d0f6f,0xe46d0450c4d211d86e92c490f)
noncomputable def gateData156 : ℕ × ℕ := (0x8e3d266e06edd8786c7bb69418317ba4ab389dc2b3d72e58bda0e2e87cb9b74850470d0a3c5d73de9b9cf206f9c953c82b5f9b303041d541,0xe5ffa601e79d365c2db5bf641)
noncomputable def gateData157 : ℕ × ℕ := (0x91c3ef2250f9c5d2c927294f08978104187ad0cfba8c0b7b0a095756e38d055c720a239da6571c56ce523d77a415630ff8ff0a1ebf727063,0xe8a1391fcc25dfbff917c1fb2)
noncomputable def gateData158 : ℕ × ℕ := (0x91bbe89dac787e136b4d9042f002375c3a6ba663ecad7207c42877132fd51d5686fb4185f48266f8a82242432fcb0792985306c5d8f073d3,0xeb5c20920b565113afa941d3b)
noncomputable def gateData159 : ℕ × ℕ := (0x953d087c57a5d1f93b59fba6a4af054e0432a6180133f590bbdbc0107f30e77aafaf87cea1aef02c6a92db98dcf3a421052c389d949605d2,0xf01eba8085e23d93eeba651fe)
noncomputable def gateData160 : ℕ × ℕ := (0x98bde0cd51c475ac46ef0e588ab53a26926515b2317a43aed78626262e5c005031aedf81c01d543b36ea609317f75c0c3cce4ef7665d0da7,0xf52d122835349c2a969b10652)
noncomputable def gateData161 : ℕ × ℕ := (0xa347a49b3eaccc22a830e4cf9d15e7318f44f296aed5c8a8f6b0e65f0f471e4be4088723330759e432cfab66b662b3e0339646b471117a2a,0x102a89ecc1b4c204fdfba5390e)
noncomputable def gateData162 : ℕ × ℕ := (0x280d359ca86e9bc6bb2fe8ebf51454a70e11ab4d8b2df7e5b716eca4e1ed81f2abac1b7ef8e5e3726e8dae54faf9a79d7959,0xe1b1ef29b1a3ff6b552731dcd)
noncomputable def gateData163 : ℕ × ℕ := (0x280d223ff09896e8e3a233469c148dfe365bf7c4ef5fc990c171824e5288fb3e0d8135b99877695bba51a0852e229ea1a24f,0xe1c77c4410323fd8e40c846d7)
noncomputable def gateData164 : ℕ × ℕ := (0x280cfb801b0a107659964380c3fca56c7b1645be7b952c7b84d776d9e42b96391baa93cf6bce8ac7fc6f7f93c75c25190b7b,0xe1f2b028d27a13c4e1aa3345f)
noncomputable def gateData165 : ℕ × ℕ := (0x280cade6b696ac415d3c0547e1cc63e02b1f2882824cb6355b577d9fef9c027500365e9f3e18d28e67c286949869fe370572,0xe2497f64f372e0ebbaf6db4f6)
noncomputable def gateData166 : ℕ × ℕ := (0x280c124bf6036dbc53fbc6cd939286077e0ba00e94ba85471cee20b0981980e8571f2ed8312ea8e973dd948437ff2964c8af,0xe2f8c1536140162fdd4468c0d)
noncomputable def gateData167 : ℕ × ℕ := (0x280b667f1dea4eb7350cb09d187daa4f7eab2fd219cbf27265570151189227a02ce40a4a2907a878f4f25a0df072fbbf0110,0xe3bc1d1fc2612fb51d3a20f10)
noncomputable def gateData168 : ℕ × ℕ := (0x280aba0495c29f9ade93a95decfda57888809483c82fae5b4223020a3d4cb961405e2e2b9ecb7d52625e22720ac3b82bf69a,0xe4823d5023ffa38a440ab9f16)
noncomputable def gateData169 : ℕ × ℕ := (0x28095ef820c12fb1139f88ef49478bf471b884f9f837acb53932d0009be1467b37b1c8600b64dd60c288ac967718928a7251,0xe617179a2acf507e54acfa5b4)
noncomputable def gateData170 : ℕ × ℕ := (0x2907786d8c0bd23911163d5d27326527ecb7dcc18659265f7d361dfd2836d53e1277c106b7e89d13e3c0e9c0408a2af7d85c,0xe8ba7fc5aada0785258951458)
noncomputable def gateData171 : ℕ × ℕ := (0x2905334cebea096af18f2e13c1a4dfd63677abd7292ff02d5df77ab06c3184b78fcd8ce39b3979a2d3f06fddc96375b75e5e,0xeb7969c188500e2ef9a463a52)
noncomputable def gateData172 : ℕ × ℕ := (0x2a01b2df9e4d5596d533f55ac374d063fc024bc73f808733779e25f63edb5d71f9738985dcb46ec29688365504de954b23d8,0xf0411a86cdcf99b63e9c5c15e)
noncomputable def gateData173 : ℕ × ℕ := (0x2afe1e1ecbb95bb5a06080ad25283008f1c29dd33de574cd144a6d93c09c544d4198578d2532a8ce9a649c9dbc63cbb60252,0xf5551cf61a8c8710cc043a84a)
noncomputable def gateData174 : ℕ × ℕ := (0x2df56aa7931f55a29ebf93094704f8282cdaf796733701db0692a15bd0284a869f7d611ae2de5c1daa87feaae7581126e81e,0x102df748db528c6fbd40a8e3fc)
noncomputable def gateData175 : ℕ × ℕ := (0x405c45a38c83d8b82d7a9dff7e557af7d181f8a520b90fd683,0xe1b96fb6d530ac25fce33c139)
noncomputable def gateData176 : ℕ × ℕ := (0x405c2674cffe6034afdb98643fd3853c221b5ab779bbd87151,0xe1cf09bd7898b3c8cf4d7b705)
noncomputable def gateData177 : ℕ × ℕ := (0x405be80d13cf50e859e6a6381accf1038c6309c96bdfbffc1d,0xe1fa578d52fd0276a99f7ec66)
noncomputable def gateData178 : ℕ × ℕ := (0x405b6b14588173637ce58507ed5d03b00a3c9f3af62cee3050,0xe2515aea81ff2d967b41a05a1)
noncomputable def gateData179 : ℕ × ℕ := (0x405a707c1cd8d420ad86e873ddde4e5849a352683a2ae23dc1,0xe301064bbc753b1e3d2f1b7ab)
noncomputable def gateData180 : ℕ × ℕ := (0x40595bcfcc5bf76375460a2d77e3a28522165666181ef90741,0xe3c4d7f7f0087d72758a7bdb4)
noncomputable def gateData181 : ℕ × ℕ := (0x4058460cd9d5c8aabac8dcd99951c8da03900f258f7bbe9a1a,0xe48b7011268a18c135e4e90fa)
noncomputable def gateData182 : ℕ × ℕ := (0x4056172c008a5de0d25abbaaf5b01a9b9d45df5e67c9571a67,0xe62140903f22ab71141f54e21)
noncomputable def gateData183 : ℕ × ℕ := (0x41ee678c0f60659887603f1199a821e12c6e382d197e034eac,0xe8c574c06545107dffc2ac0f0)
noncomputable def gateData184 : ℕ × ℕ := (0x41eabfbe21beed1b0715d35994111d7ad49bab40e871f6e2f5,0xeb861b5c9ccef367ec28a7296)
noncomputable def gateData185 : ℕ × ℕ := (0x43807c03e62cb04fa3d5ad4ae1ed139975f98131245c45fa09,0xf05001996fd8572d8134036cb)
noncomputable def gateData186 : ℕ × ℕ := (0x4516177eff862a081621de38c1d9afa10eb560f5ad0202d2e9,0xf56679ee7be79a699aaf79bb6)
noncomputable def gateData187 : ℕ × ℕ := (0x49da334e4b11a475ea86882b51f1d4156ab8486edc821328bd,0x102f74033151ad5ef6a736268c)
noncomputable def gateData188 : ℕ × ℕ := (0x1f985b0beea6ec4f2e2d5f365e95bae6a0a189c5034a8f2bc83b18572b94556580a6037aaccdffcd93098a048a77842b18eece8b718284e0f25916fff9b57,0xe1c9928baf1b865941f502fc9)
noncomputable def gateData189 : ℕ × ℕ := (0x1f984baa95dd0088546766a86b30d3ba7a42420a71efcc6cc795a175fa31b3ddf629050422baf6d19468f47fcb95d7d297a459d19d1bbd5c9e45d121a03fe,0xe1df48547e113d2d5cf89326e)
noncomputable def gateData190 : ℕ × ℕ := (0x1f982ce2dfba9165f1b60791cc535c8df57545f2545391accee22e83e6a6de8c9a0523f661121f8ce2c09e73b108e40915bcaedaed55cc76d654cbe0a4582,0xe20acdd0a809da1cdd091b07f)
noncomputable def gateData191 : ℕ × ℕ := (0x1f97ef3f467ad69191087407292cdc39bc265a547e182545bd061deb8945f77db3d8f76251b6b2d98def53978bb4438baca4ec5dbc7b0a5aaa09742d652e7,0xe2624127b8e01fb210827ce9f)
noncomputable def gateData192 : ℕ × ℕ := (0x1f9773a686ea504addf862f0553f04189cfcd73643d3ea9d78fb086b3c3b98e80538920bd098891fd2a56a8670334f80e80bfe9026a66cddf3f189ef3bf1d,0xe312cf0d04cf9c90fd4fd4b84)
noncomputable def gateData193 : ℕ × ℕ := (0x1f96eb32217fa3e650e1606f740752f31e66516ed94e2d809d691e97d5aab1a291545ddf1f38d2930ef2b1def8b33dec146141c2e094ad07c2f69cfddb154,0xe3d79df1605052c6c0d2e596d)
noncomputable def gateData194 : ℕ × ℕ := (0x1f96623573d0ac993333465420379e9fb43e749e2183ee907b0b78269e9cc3cd28e7ed7629959dfee900d9081f7c75627d8ccc3a934363fd48a00a0be107e,0xe49f37a51494a03450113d11f)
noncomputable def gateData195 : ℕ × ℕ := (0x1f954e97e6cc47da95ff8217c9033720cee20a20c5c58b6cbf34fb2c66bb27920590fcbebfa542e045b079fccd38b9f7917fd539204bf67cafb776d1d6cec,0xe637191c43c2c1ed6a924b472)
noncomputable def gateData196 : ℕ × ℕ := (0x205dbe5d0e7b8f1d3f429397aa386bdf85dac8006c86baa0ee596a795cd6fd9ee8b24f42e114875e0a2b949670f6bc96aae4c3a9ccf64db32a234bf13881c,0xe8dd057b47c194ae3a03782a3)
noncomputable def gateData197 : ℕ × ℕ := (0x205ea2b20e13b85604a0625a72849dc042d1d9b55ec02c5d208c54225ca8078a18fd0e4e36c934bbc7f9fa5f7736690d365faa70776e41bfa28a4e40dedb5,0xe7879f94e3fd8b8894df12c57)
noncomputable def gateData198 : ℕ × ℕ := (0x205e30b94e0a71063145fd939d0b522b0651ab643269bc414009363a6c674f64aa80132aa0a9649f35514e2c144755f0afc6ec580bc01abc375ff2e9d9d62,0xe8314beab8079fdd5657f5f92)
noncomputable def gateData199 : ℕ × ℕ := (0x205bf0e4de6827cad87ad8526b8ca2d8d85f504c408c73196fcb5b3c07d9df98d7e8fb1bb69370f80c441f000e6630b78a9c16a45cf86401713ff8c6509c9,0xeba1679e47cd572f6f32cd4ab)
noncomputable def gateData200 : ℕ × ℕ := (0x205cd872ef885950d24654f134c470a29c0e224e379956ea3a64290448c7da729e6e2ccb50f4f9098b017b1071c1554e17e2da3a625e0ed848ab430bede41,0xea3ad0f4086981327b2918e00)
noncomputable def gateData201 : ℕ × ℕ := (0x205d4b9b8a9955f6c08eee5dd933da8a9fbe57d709e4ad8ef02a1c366da9effe7a665a6ffc7b1bc3fe575d175e4b6a30baf5fda13abcff102aaa4fc892a6d,0xe98ad85597e9ec83876c41bcb)
noncomputable def gateData202 : ℕ × ℕ := (0x2124a4c22d114bc089d68a4bc5dab0036839b743433de9e2abfed87ebfbe56cc8a2a2ac5547c17709fc2fdbb321be5bfd96d5c07975eadcaa97c322aaed43,0xedfd4bdd1240d86d99ccf8c0f)
noncomputable def gateData203 : ℕ × ℕ := (0x21231b1841b61bd0a8893ccf9a6ed82e08afef103ddeab6c6d39927d7085a84fe508e7fdc62dee73519f27542919a0038fd64d0852b6805ac32a3c101fa80,0xf0700f71987a9e6807f4e67b4)
noncomputable def gateData204 : ℕ × ℕ := (0x21ea35100949dc00202c229dd9d500d774942624f87a5e7b2c6d502cf5cff013020edb090e33cb0b2af8dcaf55f3f2fbf5953f57cf9c0d032db04738a7fbe,0xf58bd48c63a51397c246edcc9)
noncomputable def gateData205 : ℕ × ℕ := (0x244121573af0f8d171514cb4b9926aeb83e27d29f6c83bed7f5a10e833c2110389a51361e086ce9d1d8d215ad234ab5a29f7e1ace28fb7d1cdfe6d9916a17,0x1032a7ab3638429327e7c52ee7)

/-- Four independent arithmetic certificates. -/
structure TileBundle (A B C D:Prop) : Type where
  a : A
  b : B
  c : C
  d : D

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch0:TileBundle
    (Certified 8 9 (cell 312500005000))
    (Certified 8 9 (cell 312500010001))
    (Certified 8 9 (cell 625025010000))
    (Certified 8 9 (cell 625000020002)) :=
  ⟨curved gateData0.1 gateData0.2 [0x40dad9fdd000b2c7e1a19ef54701fada5db9f2cc275ca01475b8e36af1a2496ac0b9ca1fd28b9ad4] (by decide +kernel),
   curved gateData0.1 gateData0.2 [0x11a3afb87cbf631c6503d59077a0e3a836baf2d41de1b0eed04a886b374b18] (by decide +kernel),
   curved gateData1.1 gateData1.2 [0x11a49f58700ef32b6442f5856345aad4947b3e4cbcdc1e35bdae21bc2bec78] (by decide +kernel),
   curved gateData1.1 gateData1.2 [0x3111088ab605b5ee51a5a15db298ff645dd71220fe1db090a5bda00e315cb8] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch1:TileBundle
    (Certified 8 9 (cell 1250050020000))
    (Certified 8 9 (cell 1250000040004))
    (Certified 8 9 (cell 2500100040000))
    (Certified 8 9 (cell 2500000080008)) :=
  ⟨curved gateData2.1 gateData2.2 [0x314cb4886b845199515613e7845d610ef03111e4cc73b3ffd157c208c7f3e4] (by decide +kernel),
   curved gateData2.1 gateData2.2 [0xce51b322c2ea241196373e7f8c28e6a487bc47ece2a2683cbca10f55e6304] (by decide +kernel),
   curved gateData3.1 gateData3.2 [0xc51524e6a380af49a488a16d5e9039e9a81157cdc0b6e8300a6feebd25b54] (by decide +kernel),
   curved gateData3.1 gateData3.2 [0x2362eaf6df8aebaf3bca90f614b616bb76ec3d77bc7c1e96a4d1d9c383a7ac] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch2:TileBundle
    (Certified 8 9 (cell 5000200080000))
    (Certified 8 9 (cell 5000000160016))
    (Certified 8 9 (cell 10000400160000))
    (Certified 8 9 (cell 10000000320032)) :=
  ⟨curved gateData4.1 gateData4.2 [0x97bc56b1781d57b54d212a72086fe1d204e9a086dd81116ec442f244b477431a4041e8] (by decide +kernel),
   curved gateData4.1 gateData4.2 [0x28946bbc31812e25aab50637eb3e114e1c307bbdf4ac28e91ad8bc2af5c2655c7774aee] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x27efaf05c4f0d83558ccef8d0b7687f86a7ce8b060cfec4997863a735ba1333f51b9712] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x24598a3933ea8b334d117fba9c7cc8d9b73367f84f860e49961e6c6e8c795defc794003f3c070aaa] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch3:TileBundle
    (Certified 8 9 (cell 20000800160000))
    (Certified 8 9 (cell 20000800320032))
    (Certified 8 9 (cell 10000000480064))
    (Certified 8 9 (cell 10000000640096)) :=
  ⟨curved gateData6.1 gateData6.2 [0x26ba7fce9ea418b8bb06c03a287cd3fe8500a178e23acc975179edc0ffa6897de07d0f2] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0x1865b8c617019ae36993852e70d613f5374439fd86c93c4dc28c0ce3171285d5b099aa] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x6c487ac66ca3f157b426e7d101ad98bce62dfd37d4e76edcd3eaf333914f5647de6722c28e632fe] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x60b85217c9bcfd465e09ba115fa966b8ab01601938141c0b4726cd5d15ae68b6b202ab52f2b81972] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch4:TileBundle
    (Certified 8 9 (cell 20000800640064))
    (Certified 8 9 (cell 40001600320000))
    (Certified 8 9 (cell 40001600640064))
    (Certified 8 9 (cell 10000000800128)) :=
  ⟨curved gateData6.1 gateData6.2 [0x79dfc4133e5292cb3ddd8ff757f8fe62932559da112cc52eb97aeeb1899aa0cf,
    0x66e0e2620f74b9c60e3f1d53e25e686563487c417cf89d1aba68bd60fd68506d5084b62c5b713f8a] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0x2415c9ec3a2496133a9f9ce1a554ef3ec1c8bb6405cc375baae6e2e83c271cd7a035655463cfa2a6] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0x604a289348cbc8d4b34e89d0aa7e915782717632019a0d3bbf2f828b1e52378356b6bd0b8b38aaca] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x4aa46a89df30b530d08b5e62edec35a8e5615e8c8ba34a02daf72f962f7ebce900150df8d47381a6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch5:TileBundle
    (Certified 8 9 (cell 10000000960160))
    (Certified 8 9 (cell 20000800960128))
    (Certified 8 9 (cell 10000001120192))
    (Certified 8 9 (cell 10000001280224)) :=
  ⟨curved gateData5.1 gateData5.2 [0x331b97a3b2af190e5027c2c0145e7229c2628c6d010fc2dcaa253d0fbeec568aa275ec23f5a8071e490cb40c6,
    0x3ff2148a310caf3815c8ab4f0974a67d50c12e6428be923af3f8623f4dec216a2bc189d64e0a1016] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0x3ead61bc48374862ed8e86f040fd8a963d94983fa08dad9194831528e432e353,
    0xb0a80059243433a588e35f1c81c3073df15b2c6916bf05204280bb5a6d3b0ad931a33dbd7,
    0x42b1111231befda17a499544da9914bb77dd41e65859647a6825ee71e7a237fe5f33056a0f578fe2] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x244d1c1bd0b451b978493cc17f81751a160cd7c38b663618dc3d9f3ecdbf861361001556a0340027d15e2d11e,
    0x33fd40c837dbc57dca7d4ab12893d55215495da3f33b0b70ef4d901db48eb78cd6843a10c9c665c2] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x18a717ca9ecd9a2cce3e71897feb9d0e8f4925fd3c89bb9e154383a4702f0c2a02f23ecd1467e335390edb824,
    0x2a87ade1ba6c96fd636ea46bf34dfac5d372c8f489f0394e432d852b39e2c3cea0ae9eacf60336ee] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch6:TileBundle
    (Certified 8 9 (cell 20000801120192))
    (Certified 8 9 (cell 20000801280224))
    (Certified 8 9 (cell 40001600960128))
    (Certified 8 9 (cell 30001601280192)) :=
  ⟨curved gateData6.1 gateData6.2 [0x2bf3d593feb630ed1a64eaedf7c29d3874493f987741a6d38a89671a345a3117,
    0x345f19119befa054eaf625343493dab47a7ec5ec85352acf9785dccdcb8709262e2e12d4335ac716] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0x19884411b0dd489687d82b11d31be2e324cd31ef8a0cf72eade480d1b233489c8bdb6bc22de3a91a29fd6cdb4,
    0x2b3ec793ddf6d1f54fb51a759a9cf056a499664141ed2702e1b237491c10f64b9b5aaa0831c0c44e] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0x3ccb55abbebafcc62861fe008e567b1a3fbc1917055176bdd5160220f03139f1,
    0x4115a818ed8b9a32515b2d8b0e224fc095577fda21c83892ecbf5c7331c3be7a415a755c0d0eadae] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0x66add8c8d3dd2541933f82a15ffdd4f6c4d659c7fdc7b1a29d52892d4cda7996dc52bee2b,
    0x2d8a35e79c88f573869783e2a5edc851cebd3d622e8c38a3433e3e0b3b7b9dbbe789865446b7fe12] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch7:TileBundle
    (Certified 8 9 (cell 40002401280192))
    (Certified 8 9 (cell 10000001440256))
    (Certified 8 9 (cell 10000001600288))
    (Certified 8 9 (cell 20000801440256)) :=
  ⟨curved gateData7.1 gateData7.2 [0x67363010c3699fc9239b340e29acd76178e9434207b666d7667ffdf1a109e01ce0953c8c9,
    0x2f0fb7f1ad6fa08bdf668e171d9e67142a83729b1346e66932a4692b14e091356214416086c1570a] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0xf27645c3d91efe8914aea4d4d8e01036ba020f67556b98b300b768a2676fa7333ba9478bf278d2fec7300192,
    0x4bc6e42485fcd83fd03690a77d942c19c592f7655cea3aabb11d3021aec0af47d4cb8e4d59eaa6e1dec814d37226c7bcd6,
    0x24f6dcd5cc54c4550c8512d97f5c863833337980ab918815b99e944d13481e7480d94177b69e4a3e] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x742b681bdf6cf3e8a65d371f7c0c874bf8bd5149b6ddc8c76a50e35d52bfc6240d7c1ce3ecf814518a19fd0e,
    0x3e0fc6bdd1d939c95be4712e2e82b15a67b5ba0c0f22838ab69a0cdbc78e24b87f35973ffb4030135c76369e447f3bb1f4,
    0x1eb54035cd4c0f7c8f8a7f59382f32e69347098822964b285b3bd3f5c2d31e43c6d44ae13cd10092] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0xfecc860bb76920ad58acf0a305f3722d57960ff895c219e8cd9d732ebe5466746bcd07c01c5dd1ebd82c888e,
    0x2374caf1fab791990aca9f17c5c49fc912c0716a0a4334c324e5c403f4ba90821e37c10e349ab79e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch8:TileBundle
    (Certified 8 9 (cell 20000801600288))
    (Certified 8 9 (cell 10000001760320))
    (Certified 8 9 (cell 10000001920352))
    (Certified 8 9 (cell 20000801760320)) :=
  ⟨curved gateData6.1 gateData6.2 [0x7f863be2405b9515e215a6fd80fdf84c9431cde3f01de13283e6aef0c886bfff76c8e4a246a3c8555e9ce082,
    0x404c2018f1eb47f9d33562ed1f838c0fcffc6f55b92fbf25edfd323c57db21c652ccb35f4601910770822f6b474b0f2102,
    0x1f97a35ea3b91abdc9584f2b807e7fb88dc79a309c64bfa3082c0f3e001359422f844e31967dcf56] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x27102e4cfc604e7bec5bdf9cc0d3023ec70165ba636337b1f02b908d296b246e2b38352d3ead7df77c5da0858395bc521c,
    0x35582af06b006c8a979791e831e191e84e5bb865b0bed4387bddfdd4b0c985850df6a3f5df0d6d434907b1705315ba87c4,
    0x19a5962ad5fb87b09ef7264562f91d3f94946b80ce16f34357886d5eb8e3de625d1460667c48cfea] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x1d00644905d24df5e9785d67e543de7e71ee69a4b6bcc10b7db3fec1e5ae0ba24e7ae8d31e3e902f54bb8e4644f5c1a160,
    0x2b748fb0efc56cc32cc98fd447f0a797fd61e156b56ca1cda463fe472813ecd8e9c5b7d36fad552fdf113268e605c3d67e,
    0x151fa934a030d0d1eeba07d9308a86c4fbf35f62acf24ab1d60f1b98672f076671bd8fdf5984223a] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0x27c776c7b2e9d5187082afe4b550bbf9e2a41783f521c6998a57c78025bbba5a74a7db1e8f732dc62723cb5046ad6c511c,
    0x18e80cadc076b0bae656880954087dc3dcff87d7faf2b611c14e2fe307e324883bd15ee74ecb8462] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch9:TileBundle
    (Certified 8 9 (cell 20000801920352))
    (Certified 8 9 (cell 30001601600256))
    (Certified 8 9 (cell 40002401600256))
    (Certified 8 9 (cell 30001601760320)) :=
  ⟨curved gateData6.1 gateData6.2 [0x1db03c7565d41ced0051d89e2c7c465e4292dd998c870c6422bc66abeb4838591c45bb7a9f1a0e70433adb1f39c82b985e,
    0x2d85a209b1ab19ab54b0bb26b557739e5c88a013aad9719b0b727118355b14463f1e5afee984177406f56dc6e7ee025b2a,
    0x15e7ba3f5547c298d0cb964f4f99a7d932f6b83d6fb92f36a2d0a3039b9063d1bcb690a00947fa4e] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0x4020a11bc9c3bb178785174a23a7ab142894482df1cf50cbf653108fc0523402a6ce6a7ab,
    0x5609c500e054d1f276ac07c1ca1762db1ea9e0aa79f560be8fd39cd8dca7175e7b16f4d83,
    0x5b01ee902237417a75e3d02dfaadf1251716c43919273c295c5161d0a97a3cc8e6e34ca53,
    0x211c902a9164200625452c0ac28a32928ad6efddfc659a04427ac826fc08b2255d1d66139285473e] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0x408eb62f52ede2771fc5d909a2abfb28c9fa79741bf8390af2c6c9d7daa29ea68e88247d5,
    0x5966ad9443dd49d10493db83ef751efd03be9a0a7ab68599b537b45603879be11b0fcb3d1,
    0x2278b664152849d59859e600792e45b0e98f2ca6308c82f8ccf49df5fc75dfad8a714febaceb7582] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0x28864ffaa97d329996ad754d99c64b8b131778c77225f5187caa6738272794bcce05091372c40d4cfaa328dd68db442762,
    0x1996de5cced2e7d0c2c8704d6250281b183647295c059b7ea792b7691a3973912438f31e941e8e9e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch10:TileBundle
    (Certified 8 9 (cell 30001601920352))
    (Certified 8 9 (cell 40002401920320))
    (Certified 8 9 (cell 10000002080384))
    (Certified 8 9 (cell 10000002240416)) :=
  ⟨curved gateData8.1 gateData8.2 [0x1e5e7f75defeefe9cbb25edef396a2eea7a370c2802badf7897a5509ddedfc3e1fa42748d4956b323e956f05c8d31bdaa0,
    0x3a68f53366d57d90612fa9452fa90686daf23e3774b4bec02f601ce0bfc9dd29f3f743f73,
    0x16aca9f8789149e5db058ab4bb64d41038ee9b9b28757f5c59fa5a920f87b4b3493c71038671b42a] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0x24cb390b89f79b13830919043f393813fa5b957032b62394e4678e0ff6bdeb93833aebc4f,
    0x3c83488f6d8fa746eeec9f54610b30ece7fda2e06a67facca570ecdf3763bd43f9a597b1b,
    0x17f889a4fee40bedda05993bee55f1aab671f7d81a57b65e41f31c6f7e38d1d4b0f828cd6eba9f0a] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x143c493fb1260b5e98d7a79eedb8be30d5e6c82baadfc518f5edb7b142c29fa02b4f475a06a370be9c4c81a7ecf174a264,
    0x22ce0bbdac0f1f34f7abf46d89528c3032cd5560de79bb2f67b341972d6387dc391f032c28a0611b79381295393ca2ffb4,
    0x1134ea5c7506078fb9e33fac0d74e0af41c93411cab541e2a6d9a12b394c967bcb06ea3bdf206c66] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0xc7f3cf49d9cd53f75a5fa2923b2be73d630d0e7d7560e846409da63ebfffed44055ba86b26be002f605820938f2343c70,
    0x1b33cc5bbf18926ad4e00602f3d0e997ea1c0e2ab72cea73b39e0c3c4eb6b97dd9c0513d7f4f4d38773f702a7df30bd960,
    0x1ee562e0447cea7592efaee4377300122b6057df07c8a5a9e4d4ea6ac4977eeb8774d280f79205cd46e26ce5f8ab4c81f4,
    0xe1f3e95afcd15c698609e9fb43c3ee2828ca4e94717b32d1c943ce66582a3c602f8975d489bbaae] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch11:TileBundle
    (Certified 8 9 (cell 20000802080384))
    (Certified 8 9 (cell 20000802240416))
    (Certified 8 9 (cell 10000002400448))
    (Certified 8 9 (cell 10000002560480)) :=
  ⟨curved gateData6.1 gateData6.2 [0x14df7b4aa502eea957d26b4ae2d8ad501b3da43daa65cf361cf3a4f94592d0366208e0676de5e0179ff1bd2e1c878c3094,
    0x24bed635baf83a57e1601df271ebed50d8ca1273f39955db83882d58d03d2f8930575268b0e3a979e55c16a4e5bc82be4a,
    0x11f281a042e080641a6cc5f3ba60d416bffc715a115940f3d00b257840606876ffb350610c8b6966] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0xd1a22476d7fc3d1f336d8d9abe68c09a95d61d7575c2c0e3084342ac0a36ae02956360bc0cef07529bdae98c7b6163980,
    0x1d047439b45a46fa8c486a20c62c4186f0abf9302a48fa6d47e3446095ffd1ef4e1b3e3bd4ce239226d2c8073aba406cde,
    0xe7ac1dda50b5e81a8a68d962bd034178e41910431b6b6bfba1ec9bea4b499294245f1027859ecfe] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0x59df1e9d7db1ac8e72b332d793a2942ab6efaf9123b7934840341ed1c29fec20ab1ad8f8c91d806f97ec3105a25635e08,
    0x1476e6a3d14cc132500024a10cf7932bf499c0abe21d1c4e20cf073bb03fd0f731bbbe26a798e5b79bd99e7378d2aec6c6,
    0x18671cfbae67e712b703be83b2728edab900781496d2d104c60ed2fd1aa38c827339164d9585042bfbb8cf288e1d2952e2,
    0xb22f9f6def822a8267680d136dec18fdb28beb721aeeb65152e163a7b0acf89c909fa4e1a716c6a] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0xf62e58b8e10036c6af4f717696b08b934b8d73b1432051ed542f0066ce6b4b7dc870cf566ac1e0a8309807cab839312f9a,
    0xe69aef4fa53a94aaaca107ced4d0a1172dc86fd9f7951acd11f509c98b442e5d6f2a5a1af475bd69af27ddad3b47d554a,
    0x12a4f0e95d608817142a034049e2b436902811f5f9bdcacb631c951529722503212fa44f0cfbb37c74da66fa02c6264c5a,
    0x87d1be193725c11b0a004b14aab1e8d691f0d8e6e05e559b055035d9af74e26db19c52b15252a3e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch12:TileBundle
    (Certified 8 9 (cell 20000802400448))
    (Certified 8 9 (cell 20000802560480))
    (Certified 8 9 (cell 30001602080384))
    (Certified 8 9 (cell 30001602240416)) :=
  ⟨curved gateData6.1 gateData6.2 [0x62d36096cee5fb31cee1f71daebb2340aaf26c415a0ac17e62ae4e115e495342201df1776a380a83e0aeac34b2309032a,
    0x16262b02586240605726c57403e235362dc487a5585c394fb1b24cd80e030302c13854e4d822d30ee45f92a2693000f3ba,
    0x1a9cb9ede197a8ada1c25340951d152bd410cebb4bdaa611b989e9d8f0809b5cd4a3a96cebe0c4cdcfb606837a61204072,
    0xbe03d0a7eb2e40fb6bfd8bf3216c46bf0f3bd22f781acf03956f411dcbd3a381d96fddfe0130316] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0xf742e1e7e154743f88ae0088ac6aa4922f7f53112e50bf9892fe51ff6b880350ddb43133cf35aeabf9749365af8e3e22fc,
    0x1002d7e40be7bab500696947a70fa83c3ab766dbcc331973ec9241e3a90e95bb1f6c274125723c993a8a3cfafffd5c6d98,
    0x14c19abbfa6d7b67ca6da4db73d5686e7e43d6931a9d5e50eee2f5e48582ae15dc25fe879eb76aa1e112ed8cfc6ddc338a,
    0x92dc131324f6c2ed8a8f7c6b6b0c2304ceb9cbe3b50b36ad2d887d4fcfcb524193c0998baad4352] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0x1584904c7cedcc363525c67a9b6e654b38b431bac4c0424a4cd374310eb4186713123609af354bde40f98a194b6fba6b50,
    0x26c6c925eb17c9868dbbe448b8fce4f37dd8efe873a5267baed2faedd51d271f2cccf2b3e935e31c00e0589daaae3bf370,
    0x12be5a111ca0b8fdb3dab44c7e0be903e3649cf824f3b8b9348186d2a2fbe0a9791e1945e0eab322] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0xdb3cb9198b0d54ac9d17d8399ac5a4ba1f1498d98842eb504a374e248b5a948fb3224ed3b5992947c273a9e20beaac60e,
    0x1ee9852f19529422fd77fa8c28350f684310e5630c5119c13cd593ef7aefd543ba3f15e77300ac4e858c2afb2b3516410c,
    0xf3873eaf5f0b6386b564efa8fb495b08248c27bbb5d4cf52933d9238d08318360971212a15158d6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch13:TileBundle
    (Certified 8 9 (cell 40002402080384))
    (Certified 8 9 (cell 40002402240416))
    (Certified 8 9 (cell 30001602400448))
    (Certified 8 9 (cell 30001602560480)) :=
  ⟨curved gateData7.1 gateData7.2 [0x199b67ad9617e41e670e41572ce68b7a900cccc05b771e3b1a0a4cbef4f1c6908005e7f3d,
    0x30e77a54f992e8a5b12f9ecf0aea278cb249ed1aafdc042e7a005c298b4a9ccb9ba097cdf,
    0x13d4ce83dbf5b0baf3fcebc5d79e711c11f315a81c6ed5cc610a4748d9c81effafa3f6e530e0fb96] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0xfb71a252ec45c95049657f5837919efe522d746f27ce548b45cad4e7cc41262854d4d8e7,
    0x26a81edb1812918985bd4a9c5c46fffcdcf0fa8b4333dd66cb3f156a5ed69a5fd06be5269,
    0x1029671585cfd49038af7f492ea2c58e1afdd963f163a8149b29e7addf2f3b4f681d6f798ef96c7a] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0x6c00a9b3c0690dd45565f21b4ac386edba7d4099c9723068a6da930afbc015ebfaa9a6794d0502b79765feb149a05dd52,
    0x17eac6b5f6a7e06e852d96efdb6fe9e0ee51da04adbad767b4a44647d978a49e803977d994a02ea60663714889d9ca6d82,
    0xc1b9cd6a98db14c0c02b76518d25af51853b6a169a942a0c6d1ccb2bd1f98378a933f44aca5b382] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0x8792659be54af50408d23ff00cdfefef9a6313436efd64e75282a1e10a3a6aca3f0000d5d4260b12124d64f0d20de792,
    0x11ab7ea4aa40f06af0e90a35cdb67ba72ab1143b618ce01853905a51b48d9373709ee4596af20413b31c22f48e2337b720,
    0x9532873cc7f4a2a61e9383892a584633d7aef3d52d825afea4d73256716056384fad6afa6ec967e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch14:TileBundle
    (Certified 8 9 (cell 40002402400448))
    (Certified 8 9 (cell 40002402560480))
    (Certified 8 9 (cell 10000002720512))
    (Certified 8 9 (cell 10000002880544)) :=
  ⟨curved gateData7.1 gateData7.2 [0x752da505b4b061c8fd7991576d362b0e57f3eeb150d27892e5e6dc937479987e33df6e2f75523270d63347cfefd0093bc,
    0x1e3b434a6342f05dfdecd0549785ec57fbbb541c0a98e4d07486da97f94e8ffbf0270dbe5,
    0xcfebf55ba4ca85d9c6eaf15742427e250a6259e409184e0c77dc7da939fccfce2e1d8fcd206a8ba] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0x1112f3f6a15be50328d1c43ac7e0d3ca1b92a254aacaa31767580b13786d8b8b81c0a197c58f4dfad438530293c05372e,
    0x163da8c0d8b62965550abd27e795ef2b8b810e868fceea8394d0281fdb71c9dfab45ed44f,
    0xa23a01ebed91e3a27b4d3c35f673b676e4b02756c0a71b5c7ca2dc005ee1fedc5830820ea5be032] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0xeb07c7ccdefe563916fd9c3677d4b9907e05ba2366fd7202ab3c80e1d62a1d3cc49cc063fc51605cea26e651a34b813782,
    0x8fa6ea151c4ccac47a797fa58de95ed75f7e939ea28c16708a9baaca3affb8d5a6fa7fbc414bb66c7dda7a06a23c0d034,
    0xd77acfe9dbd90b5ccb0d51bf6b3498a30736ed9ae903d9ed8f1f4e776a6ca4a7a1581fdf896a56f773ca97772fcbdef74,
    0x61f2b49f1da371ffafcb2d0cfcd00d16a1dc4566ff26865e73a022fbd9430363bcc643f9d36714e] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0xe0eaa0844884cb5d2241cf207d6f3a6ea6cffdfc266b04ecd4a3a09d612ec64614becfdc2aed7cea097bf7615d11beef9e,
    0x408a50ecbff0a759c6648bccae9f9fe397f70383b56e36cc4be34188d8b866a570b5d5018e08bd43db1147433921d6efe,
    0x8d25057dbf0424f68c5aa19aea215fe0d2760902709eaf5a722049beba4d8d16883bfb8e1dd845068346c4d777f69fa6a,
    0x3ffbb0c1f27209baae846625cd7c67b7fa763a0cd825d68c0fd31acae9543ef83b8783ca005726a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch15:TileBundle
    (Certified 8 9 (cell 20000802720512))
    (Certified 8 9 (cell 20000802880544))
    (Certified 8 9 (cell 10000003040576))
    (Certified 8 9 (cell 10000003200608)) :=
  ⟨curved gateData6.1 gateData6.2 [0xec13ae5e43c06f4412c0df84f2859b3f2d206fcf5d81cbdd98aedb8ff5f07fcd635181123654ac79d30b23dcc423a52ffc,
    0xa7a8267fe6d48350934327c9a375c8853944feeb0a3d86ea035e182bddd39703b2804e1eb981aacc88bdda9cefee14da6,
    0xf7efc3e590cf99c6aa348d0b6bdc67a716676a496c6b5338ba33cc690463c9e6c7316740b4fbe54b9e25d13af58ddbc32,
    0x6cf04408bcf9ab63d6ab91681b6a0f52a61f2bc26aa9150858a4f128376a347ec07ec40e5ee6dca] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0xe1e8cf0ee59ad0f161ea6cc4c2d27bfd1741f35fea3e3939c4c370bc67e3bbed44cd429cd81394060bcd8e90be50bb961a,
    0x57accf2082b9f6c9f8b1434fcf83c30a4afbce987ea01cf1a637ab3a6fed4ae73c43b329a86f72f402d185fa5016a3f2a,
    0xac337fc09cc987ccb5a8ff75bb2661110e6712e53615fc4d844b0469b65d09b7a30626d0feea4c57f3dea13ee8fff5258,
    0x4ab0972b5295d97a6e48fc8985582cb95820ed59942a53a28b54e850a5154165fb28dc22d3a1976] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0xd7a8f18db2677a12e878b3a644db7085f8ac82a3f0551cd75d23e47520d1a64ee02eb6a8fc6fe54beff93260edbd75dd7e,
    0xf66452268651bd661e9f03dd8f179e68f2dea7415fa3e6c8d4fbeff43a79e209d65e73baa401b43105ba84064eb5a63a4e,
    0x49af7f8f514c408d87f6e68c3d55be779bc6f9f76407efe749a97ae00069fd73ea78c96168c23a0862c63be066e8887f0,
    0x21a6ab02e7675b3335b5c070cec7030a34291e7553b98665750f7cbfdc2843b873c21df273ea012] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0xcf30bb4ce6d88e80f5d755c0c7382a67212e00579d37a676bc0dee488d2e07df1f47b431dc7ed7a76fbc2f3df618b5f9f8,
    0xee2f4f7a988a9ba7c8a443c1c2c99fe48d3d3ff11fde73dd4fcb17473d19f3e4c90c5b22d6bb9479617a0a4824bbe99c84,
    0x7417d53f49768ef99065014e3921c4c2b5547982e2467a6ae4aff4a2c9caa51d615a325977ee8d92] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch16:TileBundle
    (Certified 8 9 (cell 20000803040576))
    (Certified 8 9 (cell 20000803200608))
    (Certified 8 9 (cell 30001602720512))
    (Certified 8 9 (cell 30001602880544)) :=
  ⟨curved gateData6.1 gateData6.2 [0xd89ce03452b51c61af7bb8d1b00f552683af59f0ef45ed78afe5d5325eb47f4bd6e6cea86f4175947ea21e4b2091409130,
    0xeb5b1bdd9bf44f554fd0097a13f274e8eee40a5c08b3a79e20e97f616155f3f1d1e3353aab32e59f3c4e212ea7e9f7b0,
    0x67c6b84f5d31c4f643e4922c78c5311a87e966019f02679f942b72331ff3f57852ba1bbf369dff2ed57e3384919ce739c,
    0x2be1a37f9553d74e124137b3e240f64de834cb10799a17574737bbf16ace87ae084ba40448af3e6] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0xd0162756cc0f158d969c1eb42c2c2e0f6afeba28481b2edb30cbd3e0b56695d16a02f148db6a30b1f82a24118b82226644,
    0xf0cd32be55d75edec916b73140616eced30d77dfede346a69057a17b88790424f37e3f1bf330303c4d030b09a0d5a2ddbe,
    0x29ae1ed1cfea0f23fb3a08fa11a8dc77ac9e6a9c6e5bcb95df0982aa16cb2e570b5c72d5d4994a5b481ce6e524a95e948,
    0x102d67829da7907b0418a19fc818f197e9f5a0e75a90e9747c894a9c9e087a2c53b13a6fcac8912] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0xed1a67370d46c5bffcac2cae014ac0dac35774ca958964ac99430bafce14bd6d4c22e29704079ad835c92e9e799f47f40c,
    0xc0ff8dc0733df236cc010d13bd22fe453498e6dd195089c57e3d9fc1619bcc26a70487989f0c5a6a1b23ef895b98fac82,
    0x11a18c8baab88f8e6ce77d9cb69687d27de9a1d3f190c76b937e2425491dcc8c08c6806c7bfa1d565c895d4f95e7ab39fa,
    0x78bf6f7a26c22f0054767b1cea08b447a68e6cbc87c6a038b206d8c56aa04117918acaf5cee7d5e] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0xe2df8391cc8225968f1e1254a1caa9ff8dbb4ea404a63c48e3e668f97c9c3185a4f478b6ecb81009734b5f1de76eca359e,
    0x6f8193d88f4159dae03331323b55fa2ad6389e030beb121aa294ba4a04745a00c343ba44edf2aa1dc6d18de215dc02712,
    0xcd32020010701ffd668a3676dd2127ed9df7ef419a922093b175252d98c7f725c751de41a4951dfa938d8fe2464f695a6,
    0x56220152183c313e3bcfa8de6c24f51ea788d9695b0f5b70877538704d93e84f10d2a6dd610d9c6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch17:TileBundle
    (Certified 8 9 (cell 40002402720512))
    (Certified 8 9 (cell 40002402880544))
    (Certified 8 9 (cell 30001603040576))
    (Certified 8 9 (cell 30001603200608)) :=
  ⟨curved gateData7.1 gateData7.2 [0xee1cb8107f293da5459239c8f1f5a4d08b320e547d21b4bae25b4411e97ce049d3605214be34c2de6fcac961ba74f18694,
    0xdaf8510c39a493ce8f01207e75ca61db5bb7ea2be8eb4227904d4264f2ad2d7619d0c38b96ad923d3010e1715343b3bd0,
    0x7b231769dbdcf1a8e53e4687f99f59b029330d17a7e1f96f7e9f9eb32bd17ab89d8fc4dc0028a9e] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0xe3df287d4c32ede5a7c942a74c27ee24c9a3e0e1ff8dfbaf01e684971364378e2425f17e8d7d7e2de3d4daaaced84150a2,
    0x88281f9d6f9d3a06c2787a83c8d758916795b74171f392c157c8bf789c458906e8c8b078915eeec25e3d2d9294038840c,
    0x56cb3e19df963fa8876eeb7644cee1c0a711a8e17c62984725d6ec023cdaa20dd98e72cd874238e] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0xd98eb9a64b6bc146df6710fb22c7903a4a5c54e065a0aa643a11dfbdcf910a3427937d15fc7cdf8d7f934a653ea00f657a,
    0x2557d965debe7cceaa121efcdc9878e9f45eeacc20ec7ede063dd7b4c06aa06ea3c432f77412b1a4a4f5ee1fc0ad41a0a,
    0x87b21e075370c2d9f1235e9ea605be58fe1ccae4091821d2f9b022258158edb10e07875bec2da4c1b4fdac56d9e4d7e48,
    0x3709883a950a22b616390416f63777cd4d30a1d001e06a6c9d82be2e6e38e791e3740519a2f69e2] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0xd0fc529e5fc31bd2e2a43c0e47fb875a7ab59e63a3dbe7f6ed2c42794dbd194882bfb146d4c496b1502415a852d72e76e4,
    0xf37fc668eaf790e948693c0cf0e707fad76e0dee44b6801bdfb3ce9c5f0409c1b32eb4bdee4d5a0e951e523d98e2e2ca38,
    0x4888a27d89ac0a77071fcb66907467c3bfbd83b2ee6ca2b694176b4d5590d94d92762f9b5f561b32e3e6d6b320fb77968,
    0x1b0c7e80c7b3d9bf806bcfec039bd01d4b3bc16b3e36a8909f5a95901e63880927289fd3224b6c6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch18:TileBundle
    (Certified 8 9 (cell 40002403040576))
    (Certified 8 9 (cell 40002403200608))
    (Certified 8 9 (cell 10000003520640))
    (Certified 8 9 (cell 20000803360640)) :=
  ⟨curved gateData7.1 gateData7.2 [0xda7dd6f55d2f72a6d0eac866cc8b1d758fe3572fc4ea0bb383b1bdd5b7ddf9048ee8d97b74aa9c834276d12ef4f23326d0,
    0x3ca6e93ab3edc12e449896c8af71fbc2b62f263646150102e49a20fa6f2d4e16ebaba215a07e9f237e0e137f2db5a6e18,
    0xa9378c55f33ac0181291851f7942690aec951ca74bdc43abd8c20f86f1fcfbcd2c331ec459933fd088a936cc85c9a5b30,
    0x45bf47b29093e3d1a42115215ffc6bc205e8d337f20fc7096335abb5ff317812069007d645f8906] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0xd1e7203d890476e3612e574e36dd6a93a818216027be44b702330ed178ab2fce75b3aa13f97887238f1d8620294de96ea6,
    0xf64595b85a95f50eea915415f4a939a79fc61e30812b2153fe281e627f71dee448036751d751b7c686dc78d6472ad392ea,
    0x6901a3b66ed3a5e305c99491bbc395696fda8df64648b7cb35cf5844d2729039a47ead9ebd6f45d0934d2645f37df2cc8,
    0x292ed12a50c7bb4422ea3463880a43016ad272f17831939e8a0ed62c57b344588bfd7aed0b8ac8a] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0xc02091a6f09f266670e3613c20e86c86e82e1dbb86cf5841981341ee3a796afe8fc4f1fa9637114375d0b75ac41bea03a6,
    0xdfa8e17974b53a7c0005cda952d78893d2605ae0be10128c9aa28dfa6ebb2ed52bab6d28508d014646753881fa18ef2f4c,
    0xeb7b8b1fa3b67dfee85e0e24a7df2fecf195d7e3f7c0592aba40086547b333f99cbdaab6711f60ed63bb98e14b0a9d820e,
    0xef3b497ebca429885c2d9b37c7c489787e9bd16742defdf368270fa9e44eefc87213078e4185dbb6f2a8bad5ac9f05cfe4,
    0xf06477bc4fdb264afb383cf6df7819e1862ffd44b47798ef34fdc90ca1f5c4f684df2a2479d91b6f5f7767f87c5ba52e36,
    0xf0bd264df8e12d504ee59665b29109ddda4b2023fa7dd1ef87fa9ac8346fbe3b9d975a16f47bb238e2130a19af77427f32,
    0x70554f62af2245841083804c8fb35d64c37ae71666bf48d2fe4d27b68825774576fd1a0063a3a636] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0xc83ec0214f852777c7f8c21b101042931acd163cc7998b486cded033a9820b1ea3da960b061f1bd83966a7f241a202682a,
    0xe924a2fd719323664549a2df1befa03429964f9d96fbad3cd7936167e5ac23ab908971dc197d18b10a41a83da97c5d546e,
    0xf56ece53ff413e96737b1756f95d50d085ce706671d72c5d77a3acee8ab9dd4a64134493581b4b2275021a85dce5d73538,
    0x73aa799ba918559d0559da1095ce801ef37a753b117b1dcac12041efa5f3a2495fbaefe0e7686646] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch19:TileBundle
    (Certified 8 9 (cell 20000803520672))
    (Certified 8 9 (cell 10000003840704))
    (Certified 8 9 (cell 20000803840704))
    (Certified 8 9 (cell 30001603360640)) :=
  ⟨curved gateData6.1 gateData6.2 [0xc0f8a6e7caaebc1fbf25c2cfbf9a58d126ef3197d56e55bf31df1111c8443d051d79b1296b2a7a800415da338c0afa4dd0,
    0xe212cae8436dd1e5292a581e1518baa64b2280b98c9ca69e2cba053d71f2a2c17766321957cfdfc504024a28707c86139e,
    0xeef375312e98b41389e29904c81dd6c9206e27d60739f50b8ada743f099417417ff90771126ba66095f6df862a073c41a8,
    0x70cf55092d209f9dd9d52ecf52966b271ab4056a6c7988bf88c74894e82903b97478d150ccceefa2] (by decide +kernel),
   curved gateData5.1 gateData5.2 [0xb3225ba039770b2f90b5dd3f42eeff7219759283c5019fa5ae067cad0b7394f0f25570d4bd47aaf2f09b128e02aa390286,
    0xd347fd7e91dc14e6011463bd11a882a24edca678c0d713c9a96bde71829d90c0ffccc9e755b9681f4287eec3e7d2aabdf8,
    0xe04ae472ee16a4718a4de1304e33f00db6a8b899585fe5ed8da7eb6dc8cf19dae55634cfc23c9798a3724ed9887deadebe,
    0x6ab2cb7b9a374d0fd459ad2d71c0763fcc297b678d2c6a6563ffea1753542781d853ee2357d13e52] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0xb3f1b11759003c8c8ebc5696c9530d679adfff79da754e806da4792ae651a110f09edae2536c68c0b115705ea1034bb9be,
    0xd57b225f7b938bb75037f485e59117b0ff6c8d36bbdb85c8c465500a090ceb432aa838b8a76b9618e047ed3bfac9a94260,
    0xe38fd4c10be5f5d2c2a84d6ecb742f45f740cf859c9bdeadfba0a75a4b6d1e768cbb626fb2330673241ab49ab53eac639e,
    0xe89ea38d07b3c2813e58f70b288704506c91c2c60b1bed10280df104c073282e47e76e4d54945ebf94e4fb103dc37d251a,
    0x6cb196e5a60a94e2b9d435f7ba232d025b2a18281ea847af145f1046b266691969782525ee69be22] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0xc9170c7c9cf149082d5b21abd156db2a4736ba650be6dbc22559c3a2e2958ba77a3b32821830623588f2bf17ebf5cbb218,
    0xebb3eb5504a77ef0d3531ab62e37075c68dfb0178a6e11cdf67aa1ad031edeac04298e7d57fbec16017424a956cfc55714,
    0xf21923afeaf983807667fbaa584aee4879b34500da374dd7acea727e348d3013ada9f11f3a894c2b8ac01a35d6309284,
    0x1989d3af1688d3f561fceb184c77e1fcee554f18c2368756307d78ce344623ea2d0be4144da982] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch20:TileBundle
    (Certified 8 9 (cell 30001603520672))
    (Certified 8 9 (cell 40002403520640))
    (Certified 8 9 (cell 30001603840704))
    (Certified 8 9 (cell 40002403840704)) :=
  ⟨curved gateData8.1 gateData8.2 [0xc1d109f3a1f5f34a171ca64b59e0b59173c5963205c1fafa88ac7636d2aab549ac3425b5d69bc683ee08d49c2a46a16564,
    0xe48b4c0571d1da5d091412feb394582b3c95a632b3cd7c63ece0666706e5c1361022896f41f7436ae9efad341b074040a4,
    0xf2945ed2ac9c1cc088eb092d6f405b0e2bd64ca29c2a07d5c020fc123a88a4856b9a76a05e0c27706262aaaf91005e1bca,
    0x7221a234dbe03f4ef5d1a2e10238e787f958f3592e77e35450fa63a4f59fb418aa1619e969b855ca] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0xc2a6de3da5fff3640d8e7bc15ce06a85a269f2af28ee4177f1291638e167a2f675884175e053ec57c9e8c3556fb4b31156,
    0xe712053228a2221f186892e5651fb0c13d64e7adf699787603c1707da0fa2492f1eee3e09418dbf9a4b6b015465715ac14,
    0xf6637f7618a34272ac66fd40343e5ddfa318f36f0f71f8c03f4a583e4a4d1449eaa451c67620798ed5297fa8c7d751c06a,
    0x24317dfbbdb4384257b6fa077d81a06336b42be519692419ff5aa68704d440c0e2143386daea550f9faba898580ec780c,
    0x74a79ddc5203de52f7b23c0839e1df85d7809bf505c3fae87793bf94e87c014eea36691dcc8f685e] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0xb4b76bf9d5d6643ce6df25159b0a3525e8d1eac0ec66581fca7e501e034db5a366f4de2b9a0fd77d77cf110421a854551e,
    0xd7bfa32c26497d18d4a8faf30f7b7f9c7024f6a2aadf482f31d6178fd23ce59dc2ed5cdc4b502bf20e4fa56a5e1953b316,
    0xe70315ff6c20ce859cfd706871cc603646de821e930badfe98fe4bb413519c27a147c4664d0053f1404029e147bbe236c6,
    0xecae407f1a630b78203a8ef2c1e7f683152ccacb50638f7fff1c9363683193fbe616cfc1c6f779469ca6da20a52dbf6b74,
    0x6e13134444d75b73d38105f0fdfcb4e76f4d3c484d6c216ed380bba72171f0b7222beaa3f711ab8e] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0xb5825633d32ec63e6192dcd86988b09836980018118c845452220dc1273ec50d166ee8928ba6ad769368672233baafab36,
    0xda1f008ae048b0c2c4d575e90cfbf66f16d217836064c832da2da596051e1404474fcd8fd1927fd3223056359b3d65edd0,
    0xeaa32e8f619f24ba06717a7a4a084635169f9cd523c9944f09f58c532952651c677dcfcbfbab7914e93fd1b6c396b75b7c,
    0x6eca51b2fed85772027002b27d750a60a8c716377fa92da64e276ae709a83863064f405398bd6fb6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch21:TileBundle
    (Certified 8 9 (cell 10000004160768))
    (Certified 8 9 (cell 20000804160768))
    (Certified 8 9 (cell 20000004480832))
    (Certified 8 9 (cell 30001604160768)) :=
  ⟨curved gateData5.1 gateData5.2 [0xa7cfc3e9de4b7ca179208c22f75913645359767ae9553f3afcc83b13daabdc489d0e47cde41721c6d9031edd1abd39024e,
    0xc8ab980b2e3e6d2e68a4bcc3067c7b3923868049c2230e98ce25efe5a159c07afb3dd3b59ce9754fa28ee5ff67252ed646,
    0xd6dc9efe95bb2ad9f7e2f6eefcc6d9dde8d770885ae3c39873827fced1de782a9025962a894fb9ecee7f5e5ca5e843031a,
    0x66a88f3c37a501d4595cca77d5c9690eb62d2ec7a0de67e55d61d34ae61a3d0afc0bed8a06e92086] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0xa88c236ca62c75264a80c3000b14a971fc551129e14de8f0ba23c98f47624bfb37d96768f0e82143724a8405682835e6a2,
    0xcabece2ea71f82f18b5ffee87531d2d17bc62cdd5d99bdca94129178fa5d2fd1d18b17b3a78ffc7a1f8450850c7f58e1e8,
    0xda02ba8f189cfa879f0244b2fb4139a3d779e032bb97de0c0e994075b6974d95238fd1ab5dcbb94dd08f9c01411ab332dc,
    0x67d1b93a1689cd43c3dbed28f8812ddb1dad5456c415ee0f9e7fe1c729fd8cd40d5e74abbe9bf80a] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0x9e2963f0a7d7adef802105669ba6af5b83dac681bf7e5962e4e21c86bf984f581a7e62eac8408b93f5023b8204a016324c,
    0xbf854f68c7d2bfef32fc1c38ca3b57e735f1d9d29e7d08ff0712fb02443c11ac3dc4203994e72f2ebb6f7e59828ac799f6,
    0xced2c2eb1cb4c7ca025227d5b310909d649fb1cebb5fe8bbfbdd549894d512d9d63250f75e68156bf54358cec9ec744732,
    0xd4fecdb8a926a8133bd4e11b20ec3afd7ea28cbd4515cbd9563a5f209ea9b29e3a9125e8570cba92d86be67fe115187832,
    0x63e628ad65fc755ff3554064fec9361979232bd7e72ace9fe056f702c139efdef8ea5c917e80e15e] (by decide +kernel),
   curved gateData8.1 gateData8.2 [0xa9532f696c48d027c514a1c22229ebeca4795349581b3d7eba8982cf0b5bc4e21af36b15622f0451185d9166a4b3f84f76,
    0xcce127618559a895812de7b1b61d4e0c349e2dccc0efb1041ecf3c054d3418db723cad90e4cd383d9a66ef3f8826c65002,
    0xdd513ef64404d9b999a5296f95d64083dd1a2144d4b3dc4f758fecb862192158f0fcc0217864f6683ed00a3c0d46b53e80,
    0x690cc3fed852956dfe9895f9e61f3b4881118a5f54688391bdf0e303fe2676a60c1b088c157fab6e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch22:TileBundle
    (Certified 8 9 (cell 40002404160768))
    (Certified 8 9 (cell 40001604480832))
    (Certified 8 9 (cell 20000005120896))
    (Certified 8 9 (cell 40001605120896)) :=
  ⟨curved gateData7.1 gateData7.2 [0xaa1d407766bbde689aa6d86019d820cf077530ac25918d4ded90d65132dcb8148e94d998773b669d556598eb9bd8d1ef18,
    0xcf1ab464c9b6b1a0a9bc8bd463906b70c53ad9a2e58c0ea3dba053ceb7a8eeacce72eca9249fbf83b2c481bd878e97e12e,
    0xe0d01c8b2f3b074df5369d6e099e4d6748450f682a7877497efc226e465a03d921aad095ae884b1cd9603d7529031a0cce,
    0x6ab455a2fdbf813c259e9aaf8b1a32e185c8ecb43eca6acd18b15033a2f4d1ec6cefbf7674800726] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0x9fbca9a2cf4affecd9dd8db716aba781760dfca282e45e1aff22a43546c88dccc8a3186eeddbed93f9bb3b88b834e9af80,
    0xc3911e529808630429bea77af18c88044627f68dbdfb0389f0327c1c5be72be22ffd3a9c93c8facd8b204073870e184fde,
    0xd516efc6b6c8a1d8e96c6dab0f77882feceda02e0b057732b0b89097e095dc6dd4b6311c903631990aba6417c2dbe51ca0,
    0xdca4214de5c331d22129691db64209c94e47c22ac9f857061c269530cf6f4dceb16081055e0d92f47e48fd27f583835a14,
    0x66dc711288c71804f1310f2739a74e548939eaaaafd92d2718c31f878fde8b041d7edf55f96e0ba6] (by decide +kernel),
   curved gateData6.1 gateData6.2 [0x8ffc9fb5febc7dc8f93d3ecf994374ff72c8863878605444a3a39756e00d06d57db1bc1eb94cd6d02c580fdb6faf280b06,
    0xb190cfd645f5ea80fff19af37a2b46ef20da80a3d973b254b03d7a704d02c946932b1f4a24e6f35c767bf23957883ee55e,
    0xc2e7911c73ceed5f2c61195e633c410e938b80cb1d474d7f229cda6b559dc49ae7ca0ec4c35849cbb41b8d2a2d52a41888,
    0xcac176deceda2170daa7319a1528a35a979be280df537f54c9d97848082b9aaedddf52df559c80257741f17d7a7d98e366,
    0x5fa386eb0a7dbb6fb2ac189d900f4fe894d908266cf27639be3182fa7d00104703f6f00c868b8192] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0x91b1b71c7b13066311c0ee731ea6a55e08f947852eb554d8ee26bbdc174e9e3a620891b4593ea763540b900c264c093e60,
    0xb569ad1723796284c146b6c778820bf9e8f8ac626416e8ce894c04d63b341cd6a9eb0a69ac7b2db029c71535e681478ca0,
    0xc8eaf57d4f47c223605e43e4553517a9192111717fd6a069ff9c3b9ffdc85051a877f3c34e74d5d6be27f29961846a5a78,
    0xd275a15758def58c0ce1a539fd8b71dd234eeb85507e458b671b5fd49f94270ea96c18561e657c0b42761defe3f7751240,
    0x62cc1318f40f01e02c02d716d64d05511766a2a8a9ddd79b4e4b5863c291cfb38c39585ee1993d0a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch23:TileBundle
    (Certified 8 9 (cell 40000005761024))
    (Certified 8 9 (cell 40000006401152))
    (Certified 8 9 (cell 40000007681280))
    (Certified 8 9 (cell 40000010241536)) :=
  ⟨curved gateData7.1 gateData7.2 [0x856d074985e25eb154642160a701539d5e48d3968811e55c340422650fb7e19e0f1e3aff681d22bfe7bf1dbffb3d37e488,
    0xa736d1c2e771c3afee5904ed4b8152335265de123439d75fa0fa0a06ce250f63478a680d96ca0361539f054b3b9af3376a,
    0xbabe83ea532c798143fa15e49b63ba414d9f827d3aa9a4cd4a495df4767a7f1bedb4b0a1868b3bcd3900203d2fd582f5fa,
    0xc4bf84022636a52b7968486e5b832c3c5e91c9c08ada1db7e57d1204e6eabfc52aec943f6f8b4a74bd5cd6146a4c49b170,
    0xc96eabc8a70f920c70a306f6946e3631033d6f11f78edf445b8db015c269b525054bbb17e711111053babb88970f09a13a,
    0x5da0fa30f3e2956799f83b5c0b692d7dfad79db48275f3340ceb766b1432ad9bc908260fe3a5513a] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0x7ee8e165d08533868f6b6a3830aa4b09f016010cde3a3b6592dac608988183e00cca7f7ad7fe35af62bbd84af63121d6bc,
    0xa0f19ff91c1a2dd676551b079f8806e8e7437a2ce4198b8bb274ec70ca84ea09a11953c1ba75780859613ff7f8c7e6ac1a,
    0xb62d321fc9ed264ed91a92ef9d36d5c98b40afdd8866f1dd6cd707d308b2c600096d5c93cc58f03b64faa1bd6a71fcf5d4,
    0x58dc3d230229f9dc5792920fef018264a9eed33ba87d42b942afbe52a6f980f1a6d012f0358c8fba] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0x78badb51f0f980b39871334f051a253a712f0ed36c566462e703dd83e9aa8c827c989b8d919631f9669b9daf0b2b0e8be6,
    0x9aec757e7474bbfcf7464ce3ff1ba9b99fec191ae734ad13ac9dadfc0f1abe5759730a4778b53cd4b46a8acb5b519c1ca6,
    0xb02c30834dfa85e6f542e65a11bc37696ae536b210835820d65726196670d7e19b6af61fd2acbe6ac0dbfd4a5da7a28676,
    0x56cc4f7b0b74c1fadd552e164d963fe1482a7b1bcd3c04a811a59215bb963785d3993f68713f43a2] (by decide +kernel),
   curved gateData7.1 gateData7.2 [0x77a909065eeb2ce8913729fc77eafb66fa3c8c31b4253bc6b691ca56c7e013352ca3afe6948bbaa951cd3b059579922d82,
    0x966ed5bbe8ad5d1081cbf705348e9035bc19d731a2440391222094b96cdcc472ed071593a8f619cf0648d5a1329b20129a,
    0x51a8d0e3983aa9a766603220e887ab7ebc0cd19b70af13946a8922cf5138c4110f16f5fab1d9b612] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch24:TileBundle
    (Certified 8 9 (cell 40000020482048))
    (Certified 8 9 (cell 70003200640000))
    (Certified 8 9 (cell 55003200960128))
    (Certified 8 9 (cell 55003201280192)) :=
  ⟨curved gateData7.1 gateData7.2 [0x7f6b1595380e99f9cf15f7f79c1ecc74cacb4e1e609c4d6bbdc2ff8d918d8d91237abccb3997c9db84533a7614373a2b8a,
    0x242a6be48a9f675c9d3229ccdee157f82b8aae8d2bddb6494ea94c0a11d01b924c83ea6] (by decide +kernel),
   curved gateData9.1 gateData9.2 [0x76b35bf618bea7c9e280a431379eb111af36e0d06a0d0b6048b4b8c5d27609b3,
    0x12b4348e2269be4e1eba18eb17e1001c969c9cff37beb9127323b0d2ba7df32575551e0e71,
    0x135003b53b95bf9457a7cdadcdb7b890f20cf2d44f667dd30b80190c7ead87cd689c478a27,
    0x716fe4047e188f12aee10957bcb9d9c8646d11cdd07776c6f710243f46f9b090387c296c0f7256f6] (by decide +kernel),
   curved gateData10.1 gateData10.2 [0x3b14f98a5327e69458312dcb6e542e1b42a249dc0e9b318f90d4fdabc8a0ec849090dfa00635b936] (by decide +kernel),
   curved gateData10.1 gateData10.2 [0x679dc922a035638373d2f9b83d0acc0cf948a89156ad18e29f6d53c9c752459bd237fac15,
    0x309c167497fadc9ad82375094aacb440f8fd257d7061705823ff60f1564597da96c8d1a9524ce8a2] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch25:TileBundle
    (Certified 8 9 (cell 70004401280128))
    (Certified 8 9 (cell 100005600640000))
    (Certified 8 9 (cell 100005601280128))
    (Certified 8 9 (cell 55003201600256)) :=
  ⟨curved gateData9.1 gateData9.2 [0x6840ec451eb448504a8dc1a94643f92e0880a8531825d86797eca100bce990fe406297fc3,
    0x338fb36536607f23efb0549210371305a96d4f49381de081b1cda8759b537b471f8e7e9686edd646] (by decide +kernel),
   curved gateData11.1 gateData11.2 [0x6290a06d096df28c2f4946f92112e755d20ef63f8da48aef983581dcbfa73ceb8853f898dacf3f2e] (by decide +kernel),
   curved gateData11.1 gateData11.2 [0x68a9e4a72d954401877b61e428966d1516f981e53fb27959d4c905991abd1f21606f87825,
    0x3683d0e9e35d6333a5963dc0fea19d6f448a0962ee4092d9c404a3adb3edab0b4e5ecf417c4ef296] (by decide +kernel),
   curved gateData10.1 gateData10.2 [0x40df094f753516e599ed2300c9b04524aa2b8b714b429217a024ec1a4354ce773c5842b4f,
    0x21675eafc5cbe9744ba3bc9141b1cdaa22b3391ad7624783871c309edb7a458fa7f26528455e5b9e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch26:TileBundle
    (Certified 8 9 (cell 55003201920320))
    (Certified 8 9 (cell 70004401600256))
    (Certified 8 9 (cell 70004401920320))
    (Certified 8 9 (cell 55003202240384)) :=
  ⟨curved gateData10.1 gateData10.2 [0x2509441a482dc877102e692a15717805100233db205febd57532f8cccb5ea1386a03d3fb5,
    0x3f27ea8b57d39cd1b8f351f064a5c7d7d21fb40965f4e800801c06dc7f006b484b131adfd,
    0x1962c87b532086bc529499af6427a86b2248faa282bc93fe55cb345fbeb5774bf244599a8df83d3e] (by decide +kernel),
   curved gateData9.1 gateData9.2 [0x4147e2e06039244c88f8e845cb217a3df0a1a8924e7cb68a8137be57d05fd14394e486117,
    0x23ced3612061fadee05e028d03fcd5252912cbb622d6e564ea0a734320149af97cc6f89333ab532a] (by decide +kernel),
   curved gateData9.1 gateData9.2 [0x25584e8396de148a492e082e3b8c3549c50e56f0945b0eb7a4a6ede108ba504d88175e37f,
    0x18d03bec0c723a5b8a03ce227315e92c0db6c164dde54fd0b49fb122724a769389ae9a21636858d6] (by decide +kernel),
   curved gateData10.1 gateData10.2 [0xfeb7ba0f5007a0c42e3e37147e03b0b06f9c080726f1ba78394eeddaa99fd0879a816f59,
    0x28c87b2c011fa2b6a56dfe75e8a30ff1c1d42410a810cd5878770f0eede1cfab5fd1061b3,
    0x3167646d1cd82e9cffc48bebae1c2148b45ea7417617055b0bdfbb5d0fa3f925d5d65b2b5,
    0x121cc55745b2d814f41ad338a238334b27975fdcedd94c9773fdcd2b5bf0bb8ae386ab4efbaeb612] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch27:TileBundle
    (Certified 8 9 (cell 47503202560448))
    (Certified 8 9 (cell 55003802560448))
    (Certified 8 9 (cell 70004402240384))
    (Certified 8 9 (cell 70004402560448)) :=
  ⟨curved gateData12.1 gateData12.2 [0x13866f94b1063fbb78276b7d126170b6b58953b3b000e711f00921f78f5617efd76e152379,
    0x17f05ce12ea6ffb720c5d617acfe1ed2a928ebdd6a4097e41960cfcf44be6b916ff676bdb,
    0x20ffe46bb5649355ca356846bd051d5c139170b5308cbb57160eeb43c2c213317f899a439,
    0xc759a8ece098411ac770a28f814f0f5ca3571936b1a2db6de5c3ea92c87b7581e83567105298e7e] (by decide +kernel),
   curved gateData10.1 gateData10.2 [0x138ecaeb5ce4019de4ecc6d951dac236ebfd742790e79eedf80ab594ec7832b3017edb7bc3,
    0x19c192059671e47b90946dfbf2903e3615a00788e97db31a53b0e3ddbda5f55413795a2a5,
    0xc74c5ca914e358b208c97c15393a4bc50bb81df4187270c7ae36e90f9a698a4009df7dd1cf7f562] (by decide +kernel),
   curved gateData9.1 gateData9.2 [0x10215f59f3c83bd4ae064f9e71daeba0049eed14e2628f17cd9090991240f756a1f1a7ccd,
    0x2cc704a4aab48c5511c6e87b3357e501c56143839be9c093f08372eba81c7ce0b59f01143,
    0x13c4f4a4c63b3de41f6e2a7f61e0fe795a7ad73c3de77400186265c00fe2fa0275b14f74648f990e] (by decide +kernel),
   curved gateData9.1 gateData9.2 [0x13843eb6580bbb665f0d8e0fe523057e970dbff77542f3d2fd9041ba6c73a8d5026428a529,
    0x1a988cfdb29fac475a092defb4ff3b98e16c32861f0e06bbf0a3352d5fdc7b329c121dccf,
    0xd45197cdb017e6c313301c69e5fe15c7b09eeb9a4555f75f8d5b297f9a1517a44f06ff6f05bc952] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch28:TileBundle
    (Certified 8 9 (cell 100005601920256))
    (Certified 8 9 (cell 85005602560384))
    (Certified 8 9 (cell 100006802560384))
    (Certified 8 9 (cell 130008001280000)) :=
  ⟨curved gateData11.1 gateData11.2 [0x25ac31d24433c534991955b7ea3d0e0242bbd75ba5678d8a85a2c735526739a1d3a225e21,
    0x48095d5b089282d3d73ee7b9556b110f603d6689ba5c24177fc21303bd4316939a2c59817,
    0x54bf81aa62050d1f2f72ffe8be70b00983caa3d780c57be48cf5e63a7bf1add53e0d5a497,
    0x2010654733d3ad22eb7ead31cb8aa900e57491aa4e55a9c6b34bffce59c98e7148a5ea3356d4a41a] (by decide +kernel),
   curved gateData13.1 gateData13.2 [0x13965a187b5a5d6d7bab77192e0a92b8e3d03d2f3257b447155b5176dc23e85df61d4cc4af,
    0x1e804bc93113741be87594ba91d94cad50acbf7926b0bc4a494b8f69c2127596e2f425613,
    0x2c2ea48b495369951c7d1fff4c940806cb18646a362d1903a0894e1100ded007ac890fd0f,
    0x11876f7a4059b2f110e495bef5e438d1631a7bde20387cc13dea3246fcb3dcdb89c0c9d84b1b9f16] (by decide +kernel),
   curved gateData11.1 gateData11.2 [0x9d79fc786b7e5eb65faa50a78e96cbd183aae1dc8be74fd3a68afebad01dace5bd4c82d,
    0x22e8a769d5cfa725a6cbf746183afd06e89568609ff4c4d8e89b452c54b76e51e9681464b,
    0x1282d33c91dc09b96edee553f14891cf5a0d2fd9e99726fa3ceb7587072f605082efeaf19ecece5a] (by decide +kernel),
   curved gateData14.1 gateData14.2 [0x6b27297e522d741904bf7b21f3599cbd612b0189e508bf228092eacab989b3784a74e7aeb,
    0xab142a4e115f92cd96c1b17e179f8b6995c1f0500ad08ec093986c1321181c398feadbd3b,
    0x465be0f69b2182eacbe18f8ceaedccfe030e938cf0b06096f1e716921acaaada56cffa55997b84f6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch29:TileBundle
    (Certified 8 9 (cell 160010401280000))
    (Certified 8 9 (cell 130008001920256))
    (Certified 8 9 (cell 130008002560384))
    (Certified 8 9 (cell 160010402560256)) :=
  ⟨curved gateData15.1 gateData15.2 [0x6def6d4bab22b8deeaf16a91ef64871544640393c1eb54e7e18def25044b11c5829b2969f,
    0x3c04f53f1fbb530ae656400d4e5760601ac62c681126e7486825450b97623ea3388e7bb2b08ad526] (by decide +kernel),
   curved gateData14.1 gateData14.2 [0x2775061a8789395a0f0c15375f053ffbdc766474559d1b913ae49d46307702eca6ebfe7d1,
    0x1faaf8dee7c226c77614397fae95e499c6bc1a5b27b035023d1de0469dd6a1b4ee56c5ea182189aa] (by decide +kernel),
   curved gateData14.1 gateData14.2 [0x105e28e8ac299950e57d55211b1b399b77d24184cad1b9f1d7cbc3a150cd556910d3678f,
    0x264ec89158b15af3b2afd07e1741eea1155fb30947b18b2beb0eb6e7503e4df9207be4cc7,
    0x150d4ae965d1985115d3716e9698da3826761f269d138aeec6e00c25698c31568a413432335bbb96] (by decide +kernel),
   curved gateData15.1 gateData15.2 [0x2882e28b8eae8025d8335ddde410cfadc4c568270236201468fa431d4d382c25065efb6f,
    0x316bfda2424e1e006a0e6e5ef010b0865c74f58e2426430798e856296164fd763a4c2a4e5,
    0x1ce299261f6d9e6f48d77a05fa9597b2081e18e1198a520efc4f79ae1fb347ef5d1de7ccae3b5216] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch30:TileBundle
    (Certified 8 9 (cell 47503202880512))
    (Certified 8 9 (cell 55003802880512))
    (Certified 8 9 (cell 47503203200576))
    (Certified 8 9 (cell 55003803200576)) :=
  ⟨curved gateData12.1 gateData12.2 [0x11d3026ca509af7d932fd0f3571b9984d983c139ecc5246e60c8e20fab1e2d113fe20e1b3f,
    0x9b5aba9c315e2776ed4bba576452a5a5565e1ce122a44e205706279c60e820fd35fd9c7b,
    0x135c6d83de2f3ee1b153af65361583d709a5f4b4c9ebc97aa2005376b6f42c5cd4ce5e7f1,
    0x797c8629e5d44bf256064b4be452ac8ffdcbdfbdcb3b5b87aa5f6eb9c56174fa1866d0490e75a26] (by decide +kernel),
   curved gateData10.1 gateData10.2 [0x11da4d6b0a9fd294da78dea4537c902ca3c65e3b07ed1a1175666bcd49b93c957a00fe9a6b,
    0xb4e9cf624a169a458a4479fa1254c7e5a41d52abf9a156f1a31062bf68ba65204435c429,
    0x7550ac59d6c9c9d70af04cf5a48d0134cf1b6a640bb17bee73af302b0b38607519130f26acd05a2] (by decide +kernel),
   curved gateData12.1 gateData12.2 [0xd2d7bf45c2507a1bf62c464311b8ba4b036fc2589ed7b8cd0135ec3c3075650767bf2d35bcddf6befc68f4ead0e5e08e94,
    0x136f00e3c44fe21757bc92b8de8821cf43e7835240e8ef6f68e7a030f70541f21733b1dee1,
    0x880a2619e33b9057de27530f09b7357147054f8ddfa7857f5b44aaf32f3020d89b0ecffb,
    0x3bd33c61209542c52aa97e4e04747f91bc04108e6ae133fd88270c2898285b72ca627d853b0d46a] (by decide +kernel),
   curved gateData10.1 gateData10.2 [0x1068a455643f5947166615d2af6db0a15e1e3dcd5d51a93a3efc27d575e99fdcbf0783c443,
    0x1381eba53e157ea6cb9c8f9812a6fd636056a06b91a2e63b1f32755d7eeb23739ba6e83677,
    0xa9477ae07433b3d20544fe7c0bd70fa484d5f6be5289c9be7f67c9fad2c7981a40e1ca3f,
    0x4ba650985a350ad4b6c0a546734cac3a11083c8366488bf68bcb9decdfcb569c491c6a94ec2fac6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch31:TileBundle
    (Certified 8 9 (cell 70004402880512))
    (Certified 8 9 (cell 70004403200576))
    (Certified 8 9 (cell 55003203520640))
    (Certified 8 9 (cell 55003203840704)) :=
  ⟨curved gateData9.1 gateData9.2 [0x11cf6d1b3ea67fc0cd145c8a411542b6720445b55f2d0ba094f59f641414b4661de9fb0225,
    0xbe0917d6431bf7c5911e63ee7551715a1da52fb37cdc30a254f306fb4f66295288126e7b,
    0x177524a580e7b6d677eeab73b6015d260669ac3d9fbdbd0c95b19932eadc5bfaccb7ac38b,
    0x9993799e4af60e4fdc44a51cbf6613c42de017f4df3b7bd7caa3ba9f0a41127f712bed4e5dbc03a] (by decide +kernel),
   curved gateData9.1 gateData9.2 [0xd4218b49801d81f16310e5f6367d9586031765eb6cd43afd47a7ddd72616f610e5e3668994b28294d96b7bf1faf1fd9cbc,
    0x84a4ca8d4625e8d119da33de9d4068863052cedb4af995914d20d673d9a3b3600c743d5,
    0xc2e4f13fcd78eacdb91a602f28a7ba34653f8377ccabff0c8444b0b8faded326d0a43a37,
    0x5969bc128b94c19ab0987aa8aea235e309fcc8b7b05ad093bffe738592751537971b5f466591832] (by decide +kernel),
   curved gateData10.1 gateData10.2 [0xc37ab74156db3615e9418e17f01df1ad94b48e6b7331c751fd5013f3a6fe4882b09406f6bfb7d513a2f975c4a4bf59178a,
    0xe9ac4cab66fc49cfb0639ca6258e69de22e6d7762bc4f8bf3d2ad4b565e825b02876240cc5e295f2b5b7e0a9290987f818,
    0x1875f4b335471b9b377239a320d9a4c6b3c670aad04e7d3212f1222f8bbc9e6b50a9f78899dc3c3841f4eef2ee2bcf582,
    0x49a985a1df677b6823012f849aaf79a2dc692a15997039dfb459cf6d2697eef5c065b5c5f1a37bb4c5a8c98843c08232a,
    0xea9c1845445fb8d6a8e1cd6c6fd7836832b31a8c78a3404c3eb87c8ee0314650df2e1cc4403986] (by decide +kernel),
   curved gateData10.1 gateData10.2 [0xb644afa40efc52daac0def94e54bd88e3773655c525102a6980d0cf72750af7462ea4a19760f2ee95e983116c4f269ee3e,
    0xdc7bb53972a2ed929999e73d079c04fb5621af05ae862600aab2f2a754a7002c82eb041c4e96e50563297b683c79924f0a,
    0xee5fdae61c04c3fd1621d8bf87f5b73b8e1d4bcd3aa30b9cd73ef35d66c12a41796807c342bdcaea60368f90d8ab17a178,
    0xf589fbeed6690845a6af15b2ae03d9bcf32cb75ddcbee2b59b6b75906e3fd0be1443c7ab82fb73747d3c8c05318d925ec6,
    0x71cbdd28569adf8e171fcbe9e7c74a6abdcc2089d75e4650c561e01e57d8e0827f77ed5fbc21aaaa] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch32:TileBundle
    (Certified 8 9 (cell 70004403520640))
    (Certified 8 9 (cell 70004403840704))
    (Certified 8 9 (cell 85005603200512))
    (Certified 8 9 (cell 100006803200512)) :=
  ⟨curved gateData9.1 gateData9.2 [0xf2eb06f9f4be2d9a6b37831828cc5fa9a13ac0f6d76fb93e23baa9e32bcbedf36caf0e44d,
    0x1244b3b5ae0fc52023fe9bdcf36a8297af5afcc519d86eb4a0a8e170019ebd0b2eec8e68e7,
    0x27d3b2f9d709c4a354b506e71c9c8de806a880ff276cd7cd83e84d67b48cd3a15710903d,
    0x2cfbab4d4f0d5bbd7f11e49c16c9ba37deefd51f4f36c0b7f9263bc9a4efa21ca0b74c9c7d42d3a] (by decide +kernel),
   curved gateData9.1 gateData9.2 [0xb775e9c5f32c3ae98f5db0fee8b3b11e5dcd63b30cfea0a59a1af66fd88bd390b71c2cf788227c38ab22a455ea47787042,
    0xe046fc7c57420f0bfd295b3c83a02898e6f2e12fc0796328d7351af2f3466a8687f36f38fa9b339851d154c88395df702e,
    0xf47ffd31058f2380cb075738ddc8b0fde24a03ad62fa047b8b8388f8730db6382285b6984e6b15ae61162574ef57297e88,
    0x73b1e77f00e8aa685de7338338c5a49ab91e2d8d57b77d8c3ff266498b68f0431d9e7ad9088cfa4a] (by decide +kernel),
   curved gateData13.1 gateData13.2 [0x1072cab7608c4ab91ef18595cac3aad0beae2c78a39f101dd1e1816d5fc576af6e6eb98f35,
    0x29d50ee63a1b52f5947664f7cdf26d41d05bb164fee46b95f29a3aa3110e95551a884cdf,
    0x112ac5d48393ef39f2e8e32878b0eec5b7fdaaac3494043faef500dc8b6ff952e2106623d,
    0x8123187de8cad6df6e6f15653f535185b063197f8397caaece3d2049711b47aea67f9413b2499ee] (by decide +kernel),
   curved gateData11.1 gateData11.2 [0x1083a329e7040d8b4dc845c8f40bd2c5312c0584891bfe6b595cf04dcf99438cb6098cad01,
    0x5f38815988790dfbd7ac328c894c89c042a00e1fed3f3a3a75862204fab36161a0c731d7,
    0x1748233709c3fbba65db01b26ef5262dcf18e6e3d5712dfd0b5aa028e6ca5a177f469cd77,
    0xb041bc0ddff9e227f1bc2e6ca739a1d5cb15bfef3b20053e7f50253af6ef8234820b372f93bff32] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch33:TileBundle
    (Certified 8 9 (cell 85005603840640))
    (Certified 8 9 (cell 100006803840640))
    (Certified 8 9 (cell 55003204480768))
    (Certified 8 9 (cell 70004404480768)) :=
  ⟨curved gateData13.1 gateData13.2 [0xb8a23a40d9b1aa026f302ce9977d59bf0e71a699a01d5aff605c78ba051124cf86ae37b08ec695c73f211c3ef62b79f4ee,
    0x119edf0badbd9904961ffb53286d559758e294864ff1114f56ed9164b233a0301c6018269b,
    0x137c96b6159e9ffbdf5da4313a2d9129857af7a8459c8f6dff26a38ec3c020634870f8ee15,
    0x1e1aadd98e984baf5ed4cbe34b7756cc6ccd367753bc04d74dee2779e80356c92079e2f12454856] (by decide +kernel),
   curved gateData11.1 gateData11.2 [0xe3f92cbd180ffa5cfd9cdd4452f552a545f0cd2532ae1920dd8c839df014b318656db83ad,
    0x11cdb734c1d5561a8865f53a8b6a16d435b025435545b50977ba9b29fc9ee6c87533f5c8b5,
    0x3c57ce8711f16e8402d6eefb2e9ee99d50c6582af9348b1f8047c1fb03e82304ee2262f3,
    0x47862ef1a00d84f36c8bd85c9bd4de30ab285764966df33d6477f9ed334becf77b7026530295dbe] (by decide +kernel),
   curved gateData10.1 gateData10.2 [0xa178b2edc6af7ef314154e86547027efb2a4faa4ec0a4c28c6195fa41f0dc091b4202598739c7bb60227ce065da75d82c4,
    0xc7f17cbd07041e90c29aff2ae539da4fa92bf15c4ba12156b7f37ed259640e8ef341ccf98d607ed6e2b4be033774512448,
    0xdc046427f24b5235f65a3cd39a00d9ba7d05d7a04e401cacdb2d352387afc584a926408a9c49bddb278f45284468c3469a,
    0xe54341e9fce99a27cae222e445b090c4dfc26b50b5a552c4633f3eec05bc3af86b15810cecd05332a64f6310346d17a2c2,
    0xe9484297061c338993688f35079dde837492472f04a2aa2120619abb425e65b07c0cf500e64bb3abd34e07d55194523016,
    0x6baf07d5cd5d36453dfd4f643123d4c9cddb6b215c89047e994f96cf238460c224912618e3c5c24a] (by decide +kernel),
   curved gateData9.1 gateData9.2 [0xa2b8fcac50eb1cb49ca79a5ee323bff4a40635a02bbae75be0295bcac0f4c0e591986ab494fd8425afd1ed671e193c7a92,
    0xcb601a04ec6ba56e5bf571223098fa7955f4df06ce20289604c6e489433b0b6817cf388a0d17385eac0ab418c49ddbe512,
    0xe1b3a26065e3f5c462c525af9f26120d2ff545be9d5afd3735b16acbf53bd8c42a7551b468b43fd7992f0520305964b51a,
    0x6c286cc33923a11d777a08776a1679e570a4dd3536d14a9707af055ebed112069aaf467a1ef43652] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch34:TileBundle
    (Certified 8 9 (cell 70003205120896))
    (Certified 8 9 (cell 100005605120768))
    (Certified 8 9 (cell 130008003840512))
    (Certified 8 9 (cell 160010403840512)) :=
  ⟨curved gateData9.1 gateData9.2 [0x93034c91d18c557dc3b428fff4aeb93d9cce4fa290d5efbb7727acad342d62ea0ec51a2ed932d07a5ee552c96ac92b997c,
    0xb92935faae553366f6b8d6365137203cd15d47bafe090337c517d3e793ec0c78a7850580c1d8093eec71aa1ec2f2c18eb2,
    0xcf614b0acde8b246a4e417f5ce7c51a7d75acc59dad6b7480af65af6b23260d819ec7a48d6a0d1fbba14d0b81d88331340,
    0xdb1105bf079320936d92c80d000441a09e04fadc9583d8e45d758a108a9089ad14c4110f505779f83275ffedea06d43a12,
    0x66bfb0ba33196141b8cf7d60625c9e83e3ea520bd30ad5da7ed943e98436c8189a885909defb4c8e] (by decide +kernel),
   curved gateData11.1 gateData11.2 [0x959c88a1497a05df7f16e2992c8afd552d2e72f13539c527697daaa5ef17a6bc2489abee288cf7287717616bd1009a3184,
    0xbf93bb54f92d0d56ed21e98e48f3904fa54f83475a15a66811afdfa5721b49a48031fe6cc8fbf49f1452d46c19801748de,
    0xda6c7a7f501eb28b6f91a981a14ab0b64846aca80258cd046845cbb7dce06bb13274b21e0fb134523a2eb7bc662d60f424,
    0xe9df1f8955a848d955b4708a1baad26b439d2ff705d2eaa1d202f9453842f2d2da99f7ab3af6ee06bf4ad60c0910f7de2e,
    0xf22c492000e716b575f99d28486b373c36c0f546d4c200769bf54db087c78d3f78aecbce0a0274d1c830f0489bdfb26f32,
    0x7036c31112ea2dfa2f3d4e6a660cd10eb1e8332a9c1c068268292e8c28038b3981478c945f05c786] (by decide +kernel),
   curved gateData14.1 gateData14.2 [0xe47981aa3fffdf7c25d18d747bd0d701cd9b49c5702933d939dc8e22f27a590cb97af3423,
    0x11f6c1380f72aad750952088b46115c2b1405a0fb03e91799f236bde231af2aa91ca737439,
    0x738ec5ce44a560fc69e67ad2535a3097f64520261cd6c8490eaae9bddba357e7b86f8ac5,
    0x1330ee529f99197d5bf2fb8f105d55edc7ee4e59b9d676fdcb6633284af54e6aef79b5efb,
    0x8f8d68b79e574aa50a91d0418342478eb707753599a09f923758baabfa851855450817db7c64916] (by decide +kernel),
   curved gateData15.1 gateData15.2 [0xe6b0413fe19e605604c111bafd241f5cc9b04e3e6020d82b25f6a4b3abf8f3b81ff136df5,
    0x12d022fc835ba3dfe14c4384f767a8cf3c69aabdd684f6c30cb1a4cc4d4b6e64a5ef817f33,
    0x15c2958022c7639d9ebf999b5f413b6e4961520e16cb27ba6c97dd6b1cdaf735dc8c4875b,
    0x76ff6ba0a8ffdc63468d402f7b8a4a7df1e1c21f13bbf92851a61c7a752fbd79cf53cc8fcbc072a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch35:TileBundle
    (Certified 8 9 (cell 160008005120768))
    (Certified 8 9 (cell 100003206401024))
    (Certified 8 9 (cell 100003207681280))
    (Certified 8 9 (cell 160008007681024)) :=
  ⟨curved gateData15.1 gateData15.2 [0x96e990d0aefb03a789883d37b89addccf99ef985d799edb4ddec06b0e59434cda5b926135a17e360e077cd975948a7dc06,
    0xc590eb7022d21572a9fb34fb60a9f368a4514999d67f9f02885ec3e7a9a3212669e287bd99f52253f3cc100a181d0af74e,
    0xe6c652a76395daa65aafc8f89be95ba0bf933086f37773e5a427d9af221541effbfe69197868839407dcb741e52b7d7b7e,
    0x23da9534dd8ed775fbc7d68e288e8a1b1a7a48bf36009d268b848990c7e8c191506718a3e5cde963c0847731f6f936d8e,
    0x19593f98f5609c4ce92931b3cf46f29036a5aea235e563c88ebfe0bcab454b914f3a57de0cf6dca] (by decide +kernel),
   curved gateData11.1 gateData11.2 [0x814e11cc7fd88bc08d274cbb98e6175021ec4a9020bacbc4b4332813bec73607818b3f879d09d84288f506e759df46389c,
    0xa764126cb3aa2c43782a2cabbc16f24dec46d9116423b106c823d91fe2ab630fd9f28663c99ed3349789eb428c04e8ecb8,
    0xc187bb559715812ac6d27953b2737ad83c0ed73875554db642ae458868a773eafd9fb2ac77cd732ead17436fd3f43e832c,
    0xd017a84a6231fe25e788b742b13708932fcac95d87ecc2a28cb64ee751f0acf37b6e64a2f5cae6e1c9e588711f13488c60,
    0xd84e02786c947a43e1b7e9b4416eeb75f06f09267673a6264b1b232875f18a1eb4bf16be5ce52325f96446f55b5b0dd1c2,
    0xdc1adba96d7909c55e8e2cee229bc8718d0add36bc677455fa7746a140cd212dd12a8b054bc47add7c3024d1ed8d502c84,
    0xddfd8e7bdd613cc38d0f5feaa8158e9cf57f01ed5b4353ea2c14f82d5352a1f978907bab327359241813e19206830be3c0,
    0x65aac3f4679f3b2555fb4099e0a5b8533e57ae0d18ac7a8cc41d0c6f830a59376722c6ea6f0c03da] (by decide +kernel),
   curved gateData11.1 gateData11.2 [0x7b3c5d0cacea72a480f31e573a6d078847a17ea4e57b3acd76ef59ac47b39e895f06ba0aed3f6aecae378cd9d96f7d32a2,
    0xa1170031beac664ee08c573742537e59f9d700c927b2272bcea5420fcb28c1e5813c364239dce22c2b75505b803f623370,
    0xbb81f0684533bb0819669e609f9a98738ddcc5862f7826b0f59f473e14691d323e722adcbe6fd75e7ac871c2d12aa48d66,
    0x5d8571ecf6baae804c434bf4020109cdcf055fd5359ec0fecf50bc3721cc9c353d8fd27b6797a4ce] (by decide +kernel),
   curved gateData15.1 gateData15.2 [0x8145a4aa727577be8a3bc2f30ebd03afb60bdc24057684988ed5c01f3706892631f15d78974638b1865f54cabf935c9c3c,
    0xad982c2116586e0ad619dbd389e7d7df5adcbc0e94873bfe626c755d87d7efd405a21d5ee519303464f8aab1ec400a22c8,
    0xcea61f27295d28adf493920558617d125da0544967b739292fb8be67627302d799632d693abcd7987c1b0d63bab0c7d25e,
    0xe6c7455ef20834fc5d9a420d6d533ed031b2a9fb8d31006a5d58bd287a70298419cef58d66e96a215893cd9da65eac6668,
    0x641f99142a45b032300c9449bbcb46b5f1713d90bd688b6a7b9cae3000f45d044f6f56400df98e06] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch36:TileBundle
    (Certified 8 9 (cell 160003210241536))
    (Certified 8 9 (cell 160003220482048))
    (Certified 8 9 (cell 220012802560000))
    (Certified 8 9 (cell 280017602560000)) :=
  ⟨curved gateData15.1 gateData15.2 [0x75247a33b6163c44ca5deff8fc311e45495b9d2e9fc79807b7a908df602cb1321e2f35d6e03bdd4b654ba31de42fbea1cc,
    0x979d8fb209132eaffbcfaca4c4b04a865ee889558c76879596b95bbd22423d5a93677bf783e5c084a4d576c8db31d6df08,
    0xb58c937813fb79db482035fe9429362ba85b82b7fe1c719d8b73c326fb6558a6ca597bb073efeeeba238038db32a014d78,
    0x551cf10cf45da84dd3c69bae59f42e40c1c82974fc8ade10d0b5b0dc61038ef4910996564096550a] (by decide +kernel),
   curved gateData15.1 gateData15.2 [0x7ac4a56a359a6eea95fdeea16d253e9ba5403a91a83c793b2bf2b757e67af3cdc8bfcd836128492cba47076702545f7014,
    0xb60119d09e16ac28f0eb216f094e677e75eb822b65e6ad7dc091cfc7bef5737b1ad7f2d3b11b40cfd9cb05ae55b99e50f6,
    0x32765ec3bef263a0423135d319d24db8ccf118e655e147090d5bdcaaab4b4f81e86af72] (by decide +kernel),
   curved 0x496a23d08f8952f78bebca350 0xdd84b56796ed71e8bd9feb5d5 [0x3a66ab5c153550d6fc4932dd6974d4b0543ee75132401fe491cb4ff1583762dbef7d2ba9,
    0x3af4364086336fbdf920b2c771531a9ec857f2f4cd6c459e18696eaebc8889497c1172337,
    0x659f356d0590ce60d2fcc040df74ce37a52ca0f76efd0cd1f444dac8ffe9edd0cfa4a8cc9,
    0x62d2fcc7824c2c0dbde6aff2f73209fd8199247905754968c3d35650fa873ecf5fcb1b479,
    0x6d08731a152f65278691b8ec3d53e34ca7e791da4676375ff1b919dbd9849c02cba0266c9,
    0x2a6618bcdbbfcd190135e1e6e31dc53fd74e7fc02f4f000532f322dc2999eb1da51859d1787d4caa] (by decide +kernel),
   curved gateData16.1 gateData16.2 [0x739be9a5b19d99746481110311567fb60fbf13da9184734515dc5b01496f0bbf3d9ae093,
    0x60d9a334532b493a5e581173c3919138f5769a5c21bcab182c564c0a5fac5334c056b7b97,
    0x1edfed33e78d2cae6a11569953c2e5e2608ad081ee474b4d4b869cde637f5726896dcd6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch37:TileBundle
    (Certified 8 9 (cell 280012805120512))
    (Certified 8 9 (cell 400022405120000))
    (Certified 8 9 (cell 280012810241024))
    (Certified 8 9 (cell 400022410241024)) :=
  ⟨curved gateData16.1 gateData16.2 [0x996cd03bb5a51b876aa1dbe5e7a7c963a2292c844cd7d4c8f3f88373897e243a154cee9c7c02291ec2f1e12c47ada88f8a,
    0xd2d707984233d546e84eb786dea52153d84559693f60db2f58d1cab1a1db412d36b06f297ea3fc444ecc7665bf8f7d6a36,
    0x242f9d5cf449537163ca0d262459b9803d5939636344900fc6957001543a5796ac0043a1,
    0x1d30e37067f42eabae3a8fb5fce424399fba8e123fb6093f68e0e70b02d54e7451bd9487d,
    0xc684e38ef63e8ceffb3dfc29046545624f33b63aff527faa9347b089038dd8044f0d760c734b9c2] (by decide +kernel),
   curved gateData17.1 gateData17.2 [0xc400b1e85a9acc6a114694e06bf534fd1b0b3d65d04e663bfc47667800a2b07457bd358fd,
    0x12ebd00f894aec91b691767c7635eed7a2f7a26d4d74520f8c707c6711d39d7d0684bcd241,
    0x584b3ffe1ee6050bc4b9e4c3068e90347f3e5cb1f96f0722a6d8be40f6d498117f7e79e1b,
    0x2b0b5ba798dc70b374477b23228600749372aa51928f34baa9c7b54776c6abcc48ad346] (by decide +kernel),
   curved gateData16.1 gateData16.2 [0x7d963844b5fe18d857ad3adfe6040259acaab82f063c87c014dabcf1cb3cb16557937c17e764585226d203ec079f464b38,
    0xab2743c2e0968e2c08064b80c835fe75bfe8b4cb6c3851d7fb027d6b5925987e1146c94942fc9fe71125108e46b49c37ec,
    0xd2b57654f765654950bb629c4e83cb0de8eaeb1824de5bc2fe5f2710af037adf66c49a048f00393459771c276c9c539640,
    0xf414a95104397aa0fc6f34cea5efe1bd9096f3b66ba0393c815deaf49e44d13975d80aee819fdfb8c5a827cd9c69b6cb62,
    0x7083ab68e8670431abaa7e5bc339d26c637bec2f73de7f744c8bf754fbef7b7021c14f6084f140ae] (by decide +kernel),
   curved gateData17.1 gateData17.2 [0xab91ca924876e83b53c2beaa8400f2f94233b6a3fe977473ca4a6bc3ac3c6f6438568cfaf,
    0xf80e9a027e2fbf0d5d75c4ce09503dbf72425b6c980aeb2f2d6dea4bc4ca2abb0fda13477,
    0xafb7abe0d44833004a6979d27178db802635fd8cf2ca00c35ad408548158933c6af87a55e99d5b6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch38:TileBundle
    (Certified 8 9 (cell 400012820482048))
    (Certified 8 9 (cell 720032005120000))
    (Certified 8 9 (cell 560032010241024))
    (Certified 8 9 (cell 720044810241024)) :=
  ⟨curved gateData17.1 gateData17.2 [0x7caa80f58e03d66c40df8994025f2f3a4372b594fe92ee85d9b7b451ee03163755fd92514958a71f769cc3c3bd80989b78,
    0xaddb3f10c5a5d4bb0733481c328a25eeac6c2c789951ec0812f4eed574b9343f8e40169492b185ecfef633e32150b51e56,
    0xe22decb44bc906de1980f5ccbda593d38dfda191a3a5c5c9604f9728aa65ea3581d91d8a567c65eed3f7c906037e52fdea,
    0x2859adcbf864653af03a541485b1a1d16d519ce4c60fc620d94e28205a0d6ebd47eba6] (by decide +kernel),
   curved gateData18.1 gateData18.2 [0xa79d1b2f3960616100cf7a8c13049c643e19a0c510c0c321e4b2e1d8446b6a49a118b137d48d7320fe89ededa2208fe81e,
    0xbb55e0e563a4c0bbc6a486f0ad828aa6b7c2dd431acce5987a8d61c2f15bb0ce69bfb14f2bb6a186968f33227358e7eec2,
    0xd3c192c4b35c6f040529d2d428f5c362e06aa4983d3b9f887c3a20dc85a5024f938c518530eb2fa660d7d769557f7176e8,
    0xf67632f7b89ab95482634d1114a2d7fc97cead156d3fae4d772c13fd43000dd0f48fd00fce06fad00403dac24bde9d172a,
    0x1c3feed08655b11644bc6c0d967812840d90ea7af338488eb43a5a3e1ee3d2a2683b89780a3ddeca640cdab5a5de0bfaae,
    0x53d6428c3f5fb71439956ee4368c49f5a94fa0c8ada8cf575c558c3550a7aaca75d49cd0b,
    0x2e735a3fda015508fd51939cfdd3d923dfa7bf9b913bee3bd1ffe0aa6eaac6] (by decide +kernel),
   curved 0x4b6ed5fae9d07b57475a09972 0xe0dc56eeb58f634eeed63522a [0xbc0060ab0f2452088139bfb80113c7efc7a1f13ba7f55f24b6bdafef288408a1e3200ffd5,
    0x115a2db4bd58fcbe9758368e5137282204ccb64b5c31149974ccdd285a398f2c5354802711,
    0x5d8a124f1887161e657dad498c05abd592957ebe5337fe6b9500a2209db9812b4d8622] (by decide +kernel),
   curved gateData18.1 gateData18.2 [0xae81d7922e081c8fef36900b08c74f7db2c3bfb9af5457cc43098edfe63bf193471c60c4322d464d5a563c9d02341214e8,
    0xec87dde441abc3ec45bbe623584663f9053ca9aedaa209eab62b59da2fde18714705080b8298892c53fb906afdc93d8eb2,
    0x19e105d218a1cbae4e018e34bd49de50b93ea854db7d29d72c097603bf62979f47c7b605cdf5c926] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch39:TileBundle
    (Certified 8 9 (cell 720032020482048))
    (Certified 8 9 (cell 1280057610240000))
    (Certified 8 9 (cell 1280057620482048))
    (Certified 8 9 (cell 2000102420480000)) :=
  ⟨curved gateData18.1 gateData18.2 [0x94087305f4c14ca164793a3e0c485b2196c1c1b77392abd0f2f048c8edc48af9f2a76269262bbec8f28dd0b589815e8f32,
    0xa9e634238fc73c34ed06937a89af04c7076572ba0fda6326210182bc613074e12122e9a8d1e5f26c9648b27cd45f549552,
    0xce546f49a2bc1a94ab5ce9db5fb6a9e88b4369e8d4054f78795e4e0f409cb7f9d8c323369991ea2f71e412fb1ceec6b682,
    0xa78aa244dac1cb5c099cee04a8a3d7a8035484e4a39a7c9e90686ffacef408e0d7e22] (by decide +kernel),
   curved gateData19.1 gateData19.2 [0x8dd19ef51400817f8966f91648585e9ca80c3ac22083a46944268ddf3cd5d96d1268dd3412ca4fab6ffd30aa3238bc3bd0,
    0xb4aec8aa6b3e71cb18814447396186e33bc414b9cdc7852603f04cd6dee866714c8019d732a45848323bfbf7bfb26da464,
    0x7e7ea36c065f6ace857502211edc1952f9d8744cb9941975d318159bc33813ec609fa3a64b45098bba9eba6abb95cc2e0,
    0x951dcb1206ddf8b7bc9df0f68c9d1f647cde4580d40ba75c92691369a618eebb] (by decide +kernel),
   curved gateData19.1 gateData19.2 [0x9e44504121f20190143facb37217064b7d0ec33ae6052ec5e3dcc97e5f110ab04c8150cc40fbb1773743f4f8a2a07a629a,
    0x132f5f23f42a128a944773930e27c35273fca4058abc49742de54f8a23b5773f54ca884c59] (by decide +kernel),
   curved 0x537f3dd4f90703cf11a0ad8d8 0xf1a498a80ae576669687532f7 [0x8200f8746da6f605e473743883916f51fe9579a3649d38ac48dd69b26614dc9b8f8982e55f69d019e461c8a50e0a5ae566,
    0xd1f81396a541c4d5388f81698e39237d6d9493ecd782ad9a688e05e60edd139cf8ed31f47f1b2806c394918b3b7c624e56,
    0x14da5ff8ff4a6432e700b65da1fa56fa67aa86ba46e8363f6b32392a591da935] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch40:TileBundle
    (Certified 8 9 (cell 3000160020480000))
    (Certified 8 9 (cell 3840240020480000))
    (Certified 10 11 (cell 625000010000))
    (Certified 10 11 (cell 625000020002)) :=
  ⟨curved 0x598bdc8d284f410acac3cc366 0x10037e134a1a76586908ed531d [0xf058be7afef316fca1669bf81fe8ba23f0e9fee02d3d455b562e8cf2dc98aa2738abfe59d] (by decide +kernel),
   curved 0x5f9b477efa06d1a8506989b4d 0x10eb1968f7c3c87dc234f47c5c [0x42f3e201d5ee01fcab07c0d0b01ab900807816a277a9739a907643d] (by decide +kernel),
   curved gateData20.1 gateData20.2 [0x3833ae40833a0812513797497b16b3568eb2f0546070b0eeb7a50a968355f1aec361e38] (by decide +kernel),
   curved gateData20.1 gateData20.2 [0x24ee2167234afdac6680ab94cb74571c165895075e5d0e6b3e5dd337d20a50] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch41:TileBundle
    (Certified 10 11 (cell 1250050020000))
    (Certified 10 11 (cell 1250000040004))
    (Certified 10 11 (cell 2500100040000))
    (Certified 10 11 (cell 2500000080008)) :=
  ⟨curved gateData21.1 gateData21.2 [0x24f5620b1902fa3738083239a5bfc684c7d109fa55b07c2fd49860df5fa380] (by decide +kernel),
   curved gateData21.1 gateData21.2 [0x4fdcfe6979bc19fb5f011358bdad813b97dd5ffed441d1abc1baa86910938] (by decide +kernel),
   curved gateData22.1 gateData22.2 [0x2b6b8f26d4a25b97bc921187cf43bd13b8e512e539ab197b66f3cb716d8eee280b78eb0] (by decide +kernel),
   curved gateData22.1 gateData22.2 [0x8ffe15c175aa0bdb0fb07c302e88dc54e7e09cb7cb0f5183cd961d0e19e5533432b6c] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch42:TileBundle
    (Certified 10 11 (cell 5000200080000))
    (Certified 10 11 (cell 5000000160016))
    (Certified 10 11 (cell 10000400160000))
    (Certified 10 11 (cell 10000000320032)) :=
  ⟨curved gateData23.1 gateData23.2 [0x1b036f8229c5e70daa4167f6754e9ae87a38df2723f12e1eeaa3e226253fe84627dac] (by decide +kernel),
   curved gateData23.1 gateData23.2 [0x1f538370a438e2376bcdfa61068e0b85b149dfda516aa6045fb28ef0e7d3b4b05c50726] (by decide +kernel),
   curved gateData24.1 gateData24.2 [0x1e37e594bf44b680317eb3bb18da968d5060047832ff2fdf4b8ee2e2b0a5051738a3802] (by decide +kernel),
   curved gateData24.1 gateData24.2 [0x10967d561cd66d1fa2a5a3d568dcce92654cc97a8864b7a6ffb4c5de94cc477c61a87208b41aa122] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch43:TileBundle
    (Certified 10 11 (cell 20000800320000))
    (Certified 10 11 (cell 20000000640064))
    (Certified 10 11 (cell 40001600320000))
    (Certified 10 11 (cell 40001600640064)) :=
  ⟨curved gateData25.1 gateData25.2 [0x1030486870cc3569d89c1fa69c30ddc91e85741be257c2d2dc3ce3a5f2ec61372a3f058111cb09d2] (by decide +kernel),
   curved gateData25.1 gateData25.2 [0x810f45db59977cdd9722e2d4fb158dad0af7f93467539cd082514d891e59b137f3082e154a734159075deb11e] (by decide +kernel),
   curved gateData26.1 gateData26.2 [0xf8fe50e3c874b3b140989a1420e33d86ae4a31c5342aab964416bcea6ab1c51ed8d28990b3d2d2a] (by decide +kernel),
   curved gateData26.1 gateData26.2 [0x42ec6b0042869ccee3d153a76aabe9201933a9253ad2c6d6e728bcc81ea7979b73375698deb90ad6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch44:TileBundle
    (Certified 10 11 (cell 20000000960128))
    (Certified 10 11 (cell 20000001280192))
    (Certified 10 11 (cell 40001601280128))
    (Certified 10 11 (cell 20000001920256)) :=
  ⟨curved gateData25.1 gateData25.2 [0x4b9f4de5abb4788930d3af9d93ae20120743a7875137c6a199ef83cd368f053757166128e8ab3735d6d840e06] (by decide +kernel),
   curved gateData25.1 gateData25.2 [0x27e56d7ca5c55e4d9d6cbfeadcb7e95135b750a5a38c22ed20b6cfd94a7aa8eacd53fbb2d035ef2e778424cd7982a7ad98,
    0x192276ccc242cc438d30e315deb04647109d08a74c8ddbfe52ff6c915ff700b3720e866e5d857622] (by decide +kernel),
   curved gateData26.1 gateData26.2 [0x2f0df365646079cfae515827b060c19c01173f1e50f380d04ca0a2058b79f85f6a43d0b29,
    0x3eea8bc163c7dadfd4a80fb80308ddd7e4afc5bd5c768177dc646a4e9574925154cef1b7af240af464dbbb20e] (by decide +kernel),
   curved gateData25.1 gateData25.2 [0xede4ac21bb30c3a50fd2a53bb26f8703f2c6412e2bac06942ba42cbe0c539071925f5008bc708977b73e76892e47d18ef8,
    0x387ac9b3aa2a4c6774c88f778c8d05918d1cc91c249a645aea258d4a97b9c74e1223653a962e7cfc1030f24fce700f7d2f72d8c2b42,
    0x1df6d36d058d031b6f0c2dffbec05e05ab2513c5fde1bf98331873e49092bd834d10539dc98fdf2e934a41552] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch45:TileBundle
    (Certified 10 11 (cell 40001601920256))
    (Certified 10 11 (cell 40000002560384))
    (Certified 10 11 (cell 40000003840512))
    (Certified 10 11 (cell 40000005120768)) :=
  ⟨curved gateData26.1 gateData26.2 [0xf0919d6339444c8795c6a5faf61af5623b02ea8281c2d48df0875abc169306b08a4f29aabb41c33fc88efb66295a7333e2,
    0x1c7ad60ff1c0034da50a11d19dccc449c0b4aae37d75e29223d4a6872b6032eca66cb5eb24b531f9368075356] (by decide +kernel),
   curved gateData26.1 gateData26.2 [0xbb616715bb5e899c9911a466eb19823d00d01f408f206632b3a4a83bcb4d8be3191c65ecb8c6cb7ec0a5f2ca52a28d05b2,
    0xfe02f79d38e9a4ed9711980cdfceaeac067d125d55d0d1ee8a4d90a0bb082a66778082a89bfcabf1746730ff63873e4ec7131548b6,
    0x1bd55ce0c39fc03c995e1a215adc7720e3adf04c2962d33504e6c981ab2883ef7af29727c917260dcd2f4c84905c9214939b560afee,
    0xd490a5fa49a4438cb5f50894fdf267c029e03cc63fe7f918d930b04335bc0d7078d5a768800f2009ebf65b6a] (by decide +kernel),
   curved gateData26.1 gateData26.2 [0x82364ab897c3d4bb377ebad4fd1f6279ced687075053b9b94475b885fb4931637c5c92c432dcc18acac4f0f869c96f422c,
    0x12e4cc103cf11dfadbc8eb2d8a9d5c23e1fb5706ca0b70f5776ee42264a0249d2210440b970b6cbdbb6bd285544ba5fbbce8d7a0800c,
    0x151eaaa470fbbba9e3aedd130b852cb3df918427966b34ae032ff60e0cfded1cae93e557481ea75d86e55efdf605446e0df34d8a0b9c,
    0xa3b30e7bb83bb6209120d2bdd50a79392fe85ab4da6845242a321c97a85822c4a2a4b034d909c3aa93c20fe56] (by decide +kernel),
   curved gateData26.1 gateData26.2 [0xbdb494931cc2ee5d8e6ea7c56b276dc73f369781b922ef23086323fa2f476c8563832fce2a17c7f5b0abb760053a6a22bf53534d93a,
    0x1085b47b82bb0885c529854a2886b7d08f453b185de4dd83051c6147819bd51e47bcd2f4432b9d9e1d76966d9029049f3315c446d7f4,
    0x4f891b2ee8fa04e453e06a823880eee3e3fa731f85fb71bce2c574dcdf4edd762252eef9a7998bda] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch46:TileBundle
    (Certified 10 11 (cell 40000010241024))
    (Certified 10 11 (cell 40000020482048))
    (Certified 10 11 (cell 70003200640000))
    (Certified 10 11 (cell 70003201280128)) :=
  ⟨curved gateData26.1 gateData26.2 [0x9e462408014f2e0fc007f63b576d5989aea2dc47de016dcb0a5601e6d6105a1f7540912fb700f8a88c86971d5e0145f31997fe45220,
    0xe86cd9951bed8863a837bb1053f84ea96648faf5de98e4c1569ed945d1cf9ae0109f03c78724d2c27ff47156826515e96b380c7fb1c,
    0x477d3275e3faf476729b20a5ffccb56f9cc6e7518f0fbcd4905f61a54f2ae346f845103be50e6fae] (by decide +kernel),
   curved gateData26.1 gateData26.2 [0x29346ea3629b2e4ca62fde2c5fcfb6c04b2c1b8c1e4b099cf85f3f9dfd4c36d8f9324e101d01ad52] (by decide +kernel),
   curved gateData27.1 gateData27.2 [0x837a9673a1d0e5bdf8d77291e4074ec3130372d9b9dad9e4b9990bc80dc5781fd12af81415be084b2db6644b6] (by decide +kernel),
   curved gateData27.1 gateData27.2 [0x2ef774bc1a0eb06edfc4667cf8b5acbf2e65f37b09caa49921d53248dfcdb38e3b0b6117d,
    0x1d8ee8b4d7bc891b948de6968dd302f2c1f64c5695d989abf68284173d4c8646d0011e9a86080546] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch47:TileBundle
    (Certified 10 11 (cell 100005601280000))
    (Certified 10 11 (cell 70003201920256))
    (Certified 10 11 (cell 70003202560384))
    (Certified 10 11 (cell 100005602560256)) :=
  ⟨curved gateData28.1 gateData28.2 [0x303860ad5534b73cdd3317821bcb6f3250ae63a184375ae393bb2b57777fed222d93cdb55,
    0xd5a295312e4f2e3ec9af58795c0252080ca7c1e9e6ba58c9177d893fc9683f0eeec7d7145a05f5c4a3,
    0x5a07dee3d791aa63d805e4dc881020a60f1f0120969d92de59d454da81495208aa23bf5a82af2b64c35970676] (by decide +kernel),
   curved gateData27.1 gateData27.2 [0xf31f4bb235b114c616b339940caf3ad945759407846469ad4b31eb3fed0a981a565bfd974846c9eefd1af56454b3dbb91a,
    0x1fc341999f78f53db31fe41747b8357c2643be0ae2ee5f8a53230cde7f229de2459363596d52a2cde838963ae] (by decide +kernel),
   curved gateData27.1 gateData27.2 [0xbf93d5cda476b1f42f027f14509e946a71304f426101dce87b032f74cfc2bcafcc0d0a9df3565ea6cd1a9d14ba308f6370,
    0xb20c8c3f1873720fce01f9f94567921a5cada4ea6895c06e9f482bb815fadda40dbc18383665a6ad76d48372] (by decide +kernel),
   curved gateData28.1 gateData28.2 [0x1a842a524c92f0106821a5a96acb3a59e9016d265c12260a4d3d0f2c9d4f83f934489984519a0cea20f,
    0x2d6944da648acc3176434fd00fcf4aa0633cbdab668361d46986c1cd49f106ded4ea7ab4353c296977,
    0x59cf24a784be811997e34599ebf41c5037d5bb5ae6f764130e4acebe12ae84bf5d88539c90e5036] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch48:TileBundle
    (Certified 10 11 (cell 160008001280000))
    (Certified 10 11 (cell 160008002560256))
    (Certified 10 11 (cell 100003205120512))
    (Certified 10 11 (cell 160008005120512)) :=
  ⟨curved gateData29.1 gateData29.2 [0x30eed903b4fcec0daee0fdd31cbb65ee522e105644771d6deba2ad654d2fa86c1dae28667,
    0x2b216eedb2f82f8b30366f3bfc4089dc127134969a735dd0809cfe121c7415ec760505edf8570c1e] (by decide +kernel),
   curved gateData29.1 gateData29.2 [0x1abd2edadc3251e0663b3442647882534ab55ba8323d00afec46fb854f79607d0ef21e169ed70c288df,
    0x3a65b6171b795ed47c28c9e60f9f2b8039cb97074ef3042db710a49bbaf27ca81ab923214a6b760635,
    0xbb017e35608ff4bb7b46c8d8c511eedeece28642f44367a24c7b97bbd1b0ec29a33079f228c9e42] (by decide +kernel),
   curved gateData28.1 gateData28.2 [0xc0b89021365006345b22f52c7d8ad4ff7b0dff10b3c3999a3f9e3418f03240ac442340db825a2e62bbd0037e9326f958ca3cbff68fc,
    0x11371fe460c84e761a810dd99d64f6990d7602348c590332c2bdb3e4167fd20602028788647ab570e0a90f15f34a5f81d4ffafd7d5fe,
    0x14ca50e82d46a0033730f9eba60177669d5f32ed9a97bfd0b65982fba63b5b7d74592016f4582b51cc1fd31028030e4fed171c2aeece,
    0x9d685d40ee50525825fceca8a1c5bcd32b79c1ba3b5355789473ac8af0d963f280a070974c2b6d9a476448de09366bdc999900e1e,
    0x1ebc6dbcc477d7ad167c42d71bb04b62908c77a3edc2e52a7c1161f8409812cc1b989a696f233132842256ae] (by decide +kernel),
   curved gateData29.1 gateData29.2 [0xc7acf7cb1e416b73ec564b312133d37a591fc035f5a65a3cd20bb9ec7977df6ddb893e5abe08f606ecc3709330ff59001c491c71dfe,
    0x175564d3ba61f7c98d6e7b30f34781adf3bde2923c3d13a605bfd19855564254559de49a66bdb18694b,
    0x3a9b086ae5fe624852f1d75d4fdb9e0fa64015934d826659ba7319c9dc36625403769a8d106d9d018288926e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch49:TileBundle
    (Certified 10 11 (cell 160003210241024))
    (Certified 10 11 (cell 160003220482048))
    (Certified 10 11 (cell 280012802560000))
    (Certified 10 11 (cell 280012805120512)) :=
  ⟨curved gateData29.1 gateData29.2 [0x98ac27b6bc3b194f6d6acf722a407e82c8d9c4fbc83189796587a1dd569b4788a9756e76a258f6f64d51da0bd2c2ecaa6fd21fe9970,
    0xef9a9cb283daa07511e1265f94ba40d798ce1cae2e84f1c965003298c5556e8a5b11fb65103b854f1283850dba9aa69d17d4737b6ac,
    0x8ab0f6317f2b63ca45f9de4bbb98ebfe640d3c28a09ddd00fd239e5166a8240ce496b33fbd48d1270488a7c46] (by decide +kernel),
   curved gateData29.1 gateData29.2 [0xa89abe94fc36c22e2d9ecd0053d85df8e2db73614dba539d0f1f5c80ef1d6adc9c891dfd1d5099bf528e42282ae9e5417e0db68696e,
    0x2895250fa4a8039c1413d91457149ecb16b0abce46db7e0e8b049be3daafde088a3c1fa] (by decide +kernel),
   curved gateData30.1 gateData30.2 [0x1b409a2f48a7fda403c75aa6791d53aca38f4de4b1bef2489f2232ab5c5b47dd792ee22d211da566def,
    0x5df683708e753cf9534e9e644924fad8327dd192988ec8cb23736bcba4a84e669514eb20d3deb6c537,
    0x47dc8f54162e49f295fa39c909dc63a2176817d051d3732921494234f3d2734ea558b7070bd17ba0c1ddc3ec2] (by decide +kernel),
   curved gateData30.1 gateData30.2 [0xcad2645f0bf60eaf4e337bf67dea4d673ee0239d54077eeabac44f9677e9bb6a74dcfbef2bc43b16c3c72b0d6bc6a498d7df20230b2,
    0x191d46339203831bef8d70e38e97412d7a71b254d9d87b0ca8fb783565e9b7734f2863277222d166417,
    0x2f5c052143d68d765ff0df25c02bfc3c62585085c953bed959be777f35a9e8927bbf7c1d5c0bc06] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch50:TileBundle
    (Certified 10 11 (cell 400022405120000))
    (Certified 10 11 (cell 400012810241024))
    (Certified 10 11 (cell 400012820482048))
    (Certified 10 11 (cell 720032005120000)) :=
  ⟨curved gateData31.1 gateData31.2 [0x10b320513cf69f928f58bb47719cecdfa68fd8a37851c6697db3e4cdde721287292ee9aec1d8dc73bad,
    0xf07510d78fcf7c14fa0e501e76d47bec02461de7aba0bf51361e052bfc01ffc1595350d03e1b4a73f,
    0x305053b802dff76085012ee9b785bc86c61b55d7dc8a32d33b6fab35cb693fa62665fe2893eaf05e] (by decide +kernel),
   curved gateData31.1 gateData31.2 [0x9fd09a7a4b04968d7166b06e1c0074d7b8548021b5d62aca9914bbe2b27e0a62040da4db4f47ca08aad4831ca1b727962d92a6a8160,
    0x125e579700b7de9adcb05947729f06d69f630c4292b72180ec6b66ac781e5e471596d5469f7904ad03b,
    0x17b1ad76443a349725d00a0bbd7a079e69edd3eb2116af0010e56bd1f789cbff7fb9bfaac8c6b63671d,
    0x3618fc84cb6fe37beeba9fb390eacb41b8c6eda4f84a3a0cf0bd29e5023334ac0fde71723efb4b4ff76f846a] (by decide +kernel),
   curved gateData31.1 gateData31.2 [0xaaad7822c908a7a2472c01ee242f9765ced9acfcb56faf7f6da4ac4e9a847c1335e3f6cb757933f2e3a72fb8212d6991e5c5f4878de,
    0x3c791012ffe44761533d584a8d5cec245207d2b828454f555b4bde6b2eccd5da2129126] (by decide +kernel),
   curved gateData32.1 gateData32.2 [0xdd68cdb9b04bdd676f63d658def79468ee15b0b951c55406502c3401aa0b310fd7dc1a081c536b12f2ae3cdd183b77828d47c8e7834,
    0x1209a4c4c29462b58a5208218f771b6a3bf9633978de9d6c5d10932d39cc4f40eedbf46333859038778ff3a0e507e0a0d35f2a55404a,
    0x2aa2effbf6e64826526b7f5da19185711f8ec35ff319cad46c397dc6fce8c49943f03ecdc13db7cf3d,
    0x29f76ddf8787486229c9ad933c574d71c4fc242d8072a7d461912592dcfcea642914d3a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch51:TileBundle
    (Certified 10 11 (cell 720032010241024))
    (Certified 10 11 (cell 720032020482048))
    (Certified 10 11 (cell 1280057610240000))
    (Certified 10 11 (cell 1280057620482048)) :=
  ⟨curved gateData32.1 gateData32.2 [0xb38634becca1dc325d70728f2400a409d51b5aed8a0eccc8f8402d7047b7f26596eb9a16d442e40e45c7912a3a78ca59851500c15da,
    0xf04062030237873bf6e2de4a3462711cb1b0ee785577269190590a86805b4c41fea3f541ec49c4b1d160c13ae0f7ac1defb1e247906,
    0x14119e51cb813959e0b485824466a0c19b9f7140445aadc243e054e65f5f88ccb8341d8498b5f210d4104dc2900e84ad42ab81cc7814,
    0xbdc84bb8e21d67526871be3b0a82783a2e4d4d1e6ca8c2fced6f7c7974a896a6dc715b57ab712ee] (by decide +kernel),
   curved gateData32.1 gateData32.2 [0xc7e6446b9abfde58ae11e17ad5b736e7a76d3687b17b9c737a7369baedd3d8df55cc11b6c48d6a0d22a3c8f3ac1a5737174226627c8,
    0x5f12ed260a1bc48dd2bd435f7f20ba321c7c403da5b6fab32430f82b92f9ad1d2c7ed7101f48fc26] (by decide +kernel),
   curved gateData33.1 gateData33.2 [0xbc80b986bc8481d5239e64363edb1b8bc523a32214c5fd21aabf1a3bf4e5a9712956b5fbe5b6d1cb07efd86798ea6008ecf7abd4a94,
    0x17755a517875d0ec6535e4849af14ed2cab151824a7f37524a24dd3ac9dbff497cc72b8d6973816d6bf,
    0x7935703d297403f95fb7edc00afa00c94c69912eda68751a18934f6123101cdfe3b8509f1] (by decide +kernel),
   curved gateData33.1 gateData33.2 [0xd3eb981ccb9ef92e0e7a2c5e2e192949012570ae16fde2113801238a55c66956934bf4c9fcdeca6a49b155f466c707f734a7e01c1c6,
    0x4198dd456dfc7bdcff421488ae3622d903e3a8caa51037697815773] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch52:TileBundle
    (Certified 10 11 (cell 2000102420480000))
    (Certified 10 11 (cell 3000160020480000))
    (Certified 10 11 (cell 3840240020480000))
    (Certified 12 13 (cell 1562500020000)) :=
  ⟨curved 0x5585d73e024edc21834a2d565 0xf5115d1ac832195e21fc2ccf9 [0xb072ac159cf9fea6e0decb8584bfff94a6bec9efed0c5c6eb7c23935bb09901c1d5bde58eba164674d9841db38f8e43b2d047c6d340,
    0x2ed65522aadbdfbfdd51ed3f6fc235e314c249a50d77bb669b958fc793d45d33] (by decide +kernel),
   curved 0x5b90340e1d10d3d3a5c4a3393 0x1051c9fe92f19b366c687edffa [0x14151b46d715bbc36e4cfebc59dc8fc2ab20ff760638ceb8c92321f8182982637a4cdcc95993ece3ddd] (by decide +kernel),
   curved 0x63a8f0e45c199f4f871ba256c 0x115258dc5ae66faa5b27e01348 [0x26f3c285ef5aaa0a57943ffacb2eebf1d23bbf9d6dca8f7d9cb2c13] (by decide +kernel),
   curved gateData34.1 gateData34.2 [0x239c46649b48b5ae17a0714958c095a292ded84883841c3b282dd50cc66b4ce5c71ddb25263f4518] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch53:TileBundle
    (Certified 12 13 (cell 1562500040004))
    (Certified 12 13 (cell 3125125040000))
    (Certified 12 13 (cell 3125000080008))
    (Certified 12 13 (cell 6250250080000)) :=
  ⟨curved gateData34.1 gateData34.2 [0x469c75ac2fa46ee2e0c65b5fe055d2b72dd3850f54ba9e78cd57a308a3253a00f7b65e4] (by decide +kernel),
   curved gateData35.1 gateData35.2 [0x46a38770f9d4d6f831e776d4a3c21f0517c959a35e10648dc3f298cd8cab46d3e70087c] (by decide +kernel),
   curved gateData35.1 gateData35.2 [0xbf1d931e4dae02856a2c34bb4e5ee42c81a599ba4799b8b4cfbcff687e96b424130e6a] (by decide +kernel),
   curved gateData36.1 gateData36.2 [0xb638b401143ec4ec3345c8b0335acea92efb87db170dcd6bdd18dceb2655585af32d22] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch54:TileBundle
    (Certified 12 13 (cell 6250000160016))
    (Certified 12 13 (cell 12500500160000))
    (Certified 12 13 (cell 12500000320032))
    (Certified 12 13 (cell 25001000320000)) :=
  ⟨curved gateData36.1 gateData36.2 [0x2700d13ec6d717b45f21ebb1986a28848a0faa4962cc19169197a4f27a9eca7c88a774e] (by decide +kernel),
   curved gateData37.1 gateData37.2 [0x2669b40ef5dc2349c6684bceb1f4aea0d59295f0d9afd55304ebbece63bfa26793dac42] (by decide +kernel),
   curved gateData37.1 gateData37.2 [0xf10439d1a84b9948ed607a4f73a155f05112cd754c0496a31748ff54c3f826847965a33d9013eae] (by decide +kernel),
   curved gateData38.1 gateData38.2 [0xf1269e5fd7d8c6a87adaad6da14b8fb01af3ee58786934f95184bf590f530336281d1e3e336a73e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch55:TileBundle
    (Certified 12 13 (cell 25000000640064))
    (Certified 12 13 (cell 50002000640000))
    (Certified 12 13 (cell 50000001280128))
    (Certified 12 13 (cell 100004000640000)) :=
  ⟨curved gateData38.1 gateData38.2 [0x5e59904c39b162a86e22fdac9a52bcab92097312ad391880eac3c253c62278ad8f671bb841fd22aac2c957fda] (by decide +kernel),
   curved gateData39.1 gateData39.2 [0xa9e44bb46593e0d6623f5739028b4f19ac0f7f637e6603d16552c353559940ce0dab25938aa80dc43de9ab50c1a4ed1a36] (by decide +kernel),
   curved gateData39.1 gateData39.2 [0x4837bc4a34e9352fba88841d75ded1300e6950ba4aab473f9b869ec65b1e976000cbf44722e2e1588e413d5804e81e7a0,
    0x9cb8577199194bfc61d209198aa39164b9b0d76ebaa687fe38721303de4d615b270852afe7c07d509c57da1c40252112aa168042c44266508a4c,
    0x50281201991bb087c4a5ee3f9c2b9a3dbae589f7d6bfc53f879c3637bafb518b237ff49db4a060581df78e454ba13fb286] (by decide +kernel),
   curved gateData40.1 gateData40.2 [0x6034b98d22a418cef00f4401d1f1325bef934d478959ec84b7d2486d6370b51857b557469c0cd5d2b610ef3f6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch56:TileBundle
    (Certified 12 13 (cell 100004001280128))
    (Certified 12 13 (cell 50000001920256))
    (Certified 12 13 (cell 50000002560384))
    (Certified 12 13 (cell 100004002560256)) :=
  ⟨curved gateData40.1 gateData40.2 [0x3e152df4965f0da9430ea1023bf269b9f7d106d8170207b74e9b868a45981af57bc8dfc39419fa3c8f,
    0x21a4d7c212360a6bfda49be34ee4c4feec76ca6ca81b4907672eda60936b2e5bc0ef56285ebdddee] (by decide +kernel),
   curved gateData39.1 gateData39.2 [0x14eee2a895bf7537941040b01db498c99e32bd198c15d53fe6e56da110617909e1c27cdc54c281d6826cec2e5d023e92f79586774d38,
    0x1ddf6c82eac3aa0dbf938107f912a62a83cf54de02248166a846803f652ba06449bfccf5a94594b5b45971b72b28aab88a] (by decide +kernel),
   curved gateData39.1 gateData39.2 [0x1075000002bd30732fdb02b110293229c9edfce33915e9a63bc8a0c9c7d980ebcece0fd2533f155ee3b3147ff738c93bf1acb758604e,
    0x3a5a4c54d66b98907437c61f264551e4a5467df5afcb113c385d0c5ed0e6f8a002d0371383f056f144affc6ddb9d5e9e6] (by decide +kernel),
   curved gateData40.1 gateData40.2 [0x10da28cc92d3acebbc5eba499177d60a549237ffc99c8185e4961b5346a2ab5f5abb20eb1f704e54095a460c1b5e494a542a1946e83a,
    0x24f8c7d16c3b1ab19def86edf7c37cb0eddd8a72572088ec007858df40c2f86ba1b5261f952c542e437fa11d827,
    0x68650310b2e2f983d2808ebf61e94b72f78ae1ea0e60a928d1015693cf79538cd3f7b5fb56f9f55a2e092596] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch57:TileBundle
    (Certified 12 13 (cell 100000005120512))
    (Certified 12 13 (cell 100000010241024))
    (Certified 12 13 (cell 100000020482048))
    (Certified 12 13 (cell 155008001280000)) :=
  ⟨curved gateData40.1 gateData40.2 [0x8a6171cdec88bff9717c1792d1b2d7afe6f3818b457c6a863f3ed51180f3af5b9cae28ccea229fafe22de6165c58e216b38322964a6,
    0x16ac34487532cd5a79e5b8d47a97c6327be279b8643a949ccc51b918bf32e91552c6b2e0797a4aefe649f4f19fa5c6b8ac9990d25e96f01e0a8dc,
    0x1bc987cfcfb7c7be7c20c6ecef564cf7a7d563b2b715691a88a00e50fecc76302fe85e8b838732412089e8d1f8b02e215b4fb225a85c67d8c407e,
    0x1e04ca8ac10e71901a769662c0894fe78823a0240515081d67f133af0a7ea697dbcb85f6614bc42aba330890ad5087a21803742aab1cc2f92f342,
    0xe67ea04ee3767ef72c9cd6cfb1e40949a08fb1b7cefab406afb9605bc26dcee48f163c325d569bb32e3ae18944fa9e3e92] (by decide +kernel),
   curved gateData40.1 gateData40.2 [0x6e63dc7cc984b734b36680ffb00691976947e2e6e77c42f8ad7ac32307633ebb44cab215f8537b252fc2ae5a19821b1e21282f3c978,
    0x14cacf45359cc391927388b06c43892b62722bfd04ea89e03af421a27ed85181ddd2d95cce2fda4fac118f3afe447d823707893399e32c19122d0,
    0x4f459e0d06b338fa4a7cb137d4dfbaca8c27358844445bcea03c8dbfc045f38a915577bff24589e2] (by decide +kernel),
   curved gateData40.1 gateData40.2 [0x255781fe91c7840504a03422df9b4f9a694d61e11ced77a757fe7c31f2fee861801316fb29add16a] (by decide +kernel),
   curved gateData41.1 gateData41.2 [0x42f21e539f408b922ff78ef53825fbdffe293e08349be8ceeddb20527a8d3c33908de150d3cb7fd62d,
    0x309dbe753a4efb161792f181af78b60d52d2d2ef4c12c796e460648e120c4049be3e366fbe9d41a6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch58:TileBundle
    (Certified 12 13 (cell 155008002560256))
    (Certified 12 13 (cell 210012402560000))
    (Certified 12 13 (cell 210008005120512))
    (Certified 12 13 (cell 320016805120000)) :=
  ⟨curved gateData41.1 gateData41.2 [0x14bf468261f3f406e886dd270cad23065f21559bb84672939c1dff8b7b0317417422e9c67c17956b96d,
    0x2d9489aeb46bf03c4b70e0abb6b98c6a94e451ce89041616c683567b6b00185a4d9a0ff728d9aacc1c40e68a] (by decide +kernel),
   curved gateData42.1 gateData42.2 [0x152c0336ff8253a075672d05b346cebac323df2a1500e958310bffb1334937c6c0398319fe48ca6ac99,
    0x10a46ca5ab6063ed4a88d2bfb0ca54c1f8a12724ecbfc5621c1ba48df011486ad48353d798bc691ab4690ba92] (by decide +kernel),
   curved gateData42.1 gateData42.2 [0x939876077cd2e8763114a72b1dd853a390aa18c51136d75c4229ff9c0b63d13056df0aa9f88d4ec5f4510a4c1d8b1bbda170f1353d4,
    0xfc286f2197efa19061a9dfa0cc62047dbc4bce21f7b1b87e7e6dded8507b145fb772396dcab3b924727643d1142a540044f0148fee4,
    0x6b93e01cdcd7ba35d60b1be501a75577312aa3b7e728ef4e8ad4fe06d8910670f3ad635d552066da] (by decide +kernel),
   curved gateData43.1 gateData43.2 [0xa01c501a7951ae5737bdeb9257cfd3e3022372e2e663f1537bea231763bc74ce422cc7b4fe1cc875936dbaa0b6190feb46bd1b27e24,
    0x25a28f4acd13f951cb5e999506fde31e42a1fb5bee0c7b19d9f2470b9f61b77d5665a45d3e64e290f275b2f1c9ef,
    0x1ad339cfa4bbbd41504a07deed59451f675fcd62c3c099e3df176ce64310b01b8836a9a91832f99e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch59:TileBundle
    (Certified 12 13 (cell 320008010241024))
    (Certified 12 13 (cell 320008020482048))
    (Certified 12 13 (cell 680025605120000))
    (Certified 12 13 (cell 680025610241024)) :=
  ⟨curved gateData43.1 gateData43.2 [0x6c73de3eed4ef04c4bce984296ff7e9d0078978b6e0368d91b925695631b82f00c1b77130c52a22f704a1a87a66d7d83a790ad18740,
    0xdbd54883af66b8054d0bcaee2bf90170dd149af9571bd4257e663dfe25836b1005a900fa03a21fd61b71b4adeabfdbea79df5860f5c,
    0x627ee014a8435bd300745f73ec968eff826a40f9dd4380bc725138a98737596635882232247645ee] (by decide +kernel),
   curved gateData43.1 gateData43.2 [0x7a6eef7d54f549e2191cb2fc81f2bc14e8ddff2c8584908d87cd2b4597f6d46c10263c152242663e15d0115cc0bc33190ca0628ec74,
    0x40f3a14ffa79ea0d944bd8a2f441bb47fc3093cb6a69548511e2208e2c9d018b2a29da2] (by decide +kernel),
   curved gateData44.1 gateData44.2 [0x11236f1059310c8b5d1fc667f8e84459ebd4ea1f0e305d82f9023404ea03abc1de8d5dd46557b13634768b53702e94325c7af10061a031b13afcc,
    0x176368b114c2e98a1903c896c33c600556aec1da32b7aec04b1dfdfef119ed118fb7e3bdffc179bd532cfb9a431ed08728d087c9d0a10a731eef8,
    0xd0fbbf21dac4901f86523d7fab5a1e1f7af1d8ce00313d4fd86c6ae38b68dfbd98686e1c448926b6a5c7cc7ab7,
    0x31eb0c0cf51121ea36db6ad2ca57fec81d46b096530e88aa34174438386b6d82aca88c2ece5958311a2a3a87a] (by decide +kernel),
   curved gateData44.1 gateData44.2 [0xd781d2737b9e8ec6373e26d0d476be75d0bcc4df35eb1e07a5a0a6cb246b94ccaaec632cc9da28afe560227f57798eea71105bf2ed029cbd206e,
    0x1328b333b1a9201c79583bbd63f54348cb1bc4b4af8dafc9c7c8c957421330237749b3f0d70e01a6e0b9369cdda0db1b6643bfb8d793b5c2cea0c,
    0x22d97858cb54dab17ed1b8a85216fa3dfe275a87ea7b06be9542de455531898db3841b1a334f95d898584f5eb4b1,
    0xb8344d131dea0999bb3688b6c205c2587462e5502c6b0324a0878065d911cf18e7e580e9d9d264a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch60:TileBundle
    (Certified 12 13 (cell 680025620482048))
    (Certified 12 13 (cell 1280054410240000))
    (Certified 12 13 (cell 1280054420482048))
    (Certified 12 13 (cell 2000102420480000)) :=
  ⟨curved gateData44.1 gateData44.2 [0xe6d105ff61f81d62c61c3a7afae810d17a8c118fa6957a980396c1aa9e4e395701d9110bc50aa754a4dc5be45f05c29b1e8047fcee9b1095ed5c,
    0x5cedaac69fd69ed0c4bd79ecec0acbeacd8e0c6f1a597f3524fade3b9fafc52d20bee5a35a3b01ae] (by decide +kernel),
   curved gateData45.1 gateData45.2 [0xe11f6b46619f8930092b4d41e0f47d16ca47844fad87c07ad44f02fa8351af5e14295f0b931eee1e03b3b7f0df1b78ccaf43938ea3241229edaa,
    0x1ef8485cb2f5573202bfeb4b1fdbc9761e36fd9cc73e569b18cfaa07596b948d17c1d96c3c7ce34ae40cfe140707,
    0xc16a4a1bc74af5ff9900a2c48c2f0c63c930370eb58a979ddb346cbbcb9315c5faf4490e9] (by decide +kernel),
   curved gateData45.1 gateData45.2 [0xfe8430b70758ddcc933e60e8ff8d3ef379b825bd6cb7e9bba6bc0caa5a804ffc0c5e81ce88fcb02e2145e93e47d0e8171ba46a7d307cc2e2cb2c,
    0x482a24f34f796fc948d2d0fa469ab6d776cdafbbba2fef0e630c9ef] (by decide +kernel),
   curved 0x5582e0db733499977018f37f6 0xf77f6b60375f59e4f556f43f6 [0xe2cd7b4ad05c62e2c763890b92ff6ad4616547ab2d73da1f68507b53cd31c75bf5cbb1586628c5dfa5927162b9d275b57894580d4ed6384b671e,
    0x71dcb78175b2d46a2685d9d14ce5b3647d4ec7fd77ecbd6e0973781480eae6e3] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch61:TileBundle
    (Certified 12 13 (cell 3000160020480000))
    (Certified 12 13 (cell 3840240020480000))
    (Certified 14 16 (cell 1562500020000))
    (Certified 14 16 (cell 1562500040004)) :=
  ⟨curved 0x5d96727ff0fa7867532c0baf5 0x1089229fc6cfff4a08eb523957 [0x12872dfade79eb5c740b4ddb354f68bf99fa44771941215bd5dfcbedacf79a4a630b3bad6e23a5ca507] (by decide +kernel),
   curved 0x65ad7c844cbda267e5304ee46 0x119bd4f6afd255f0044ea44db3 [0xe520a3641d32d5973c7a06d3e93422fb495b580caa8028768857d9] (by decide +kernel),
   curved gateData46.1 gateData46.2 [0x13e2e2ce8bf01ef098caae346d5a77445451ec00a0c75b4166fcf9ddfea7b3979ab37b3822f3fd98] (by decide +kernel),
   curved gateData46.1 gateData46.2 [0x2997a406d59d648e247d0bf5efcdeff68c0f90a189512216495fce187bd93bf6544ebe8] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch62:TileBundle
    (Certified 14 16 (cell 3125125040000))
    (Certified 14 16 (cell 3125000080008))
    (Certified 14 16 (cell 6250250080000))
    (Certified 14 16 (cell 6250000160016)) :=
  ⟨curved gateData47.1 gateData47.2 [0x29af255633c4309e2872aa5fa05383953a38d011b9bebdd74d77d7de288b84c95a2bade] (by decide +kernel),
   curved gateData47.1 gateData47.2 [0x45b3b2782e32392efdd91fbcfe3bea9a16ee2da01670b1c20954383a172912709a07c4e] (by decide +kernel),
   curved gateData48.1 gateData48.2 [0x44cb500af05b2abc948b74d0ff3774cd357b1baeecde05f7b349d15443a08fd324c0b06] (by decide +kernel),
   curved gateData48.1 gateData48.2 [0xfd7f19b028100b3b6ac7ac54dd686dade238b581822fe32bcb7bc4c6d11de8134de17a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch63:TileBundle
    (Certified 14 16 (cell 12500500160000))
    (Certified 14 16 (cell 12500000320032))
    (Certified 14 16 (cell 25001000320000))
    (Certified 14 16 (cell 25000000640064)) :=
  ⟨curved gateData49.1 gateData49.2 [0x2d18a29ed7974624559207daad56d67a5fac09a2c83017d5fb756068eaee464cdfae1392f810826a] (by decide +kernel),
   curved gateData49.1 gateData49.2 [0x62366c5dff8884f140677e049d126a2b0e2b0b4cb5f37dc3d5567c7d330929703379193ba78ec602] (by decide +kernel),
   curved gateData50.1 gateData50.2 [0x61a2aff6f1c78cd25d4749d56a94a7bf1b722f9557e923ebc424a483e9f237954ab48788b512d3f2] (by decide +kernel),
   curved gateData50.1 gateData50.2 [0x6404c7459bd053b1e8e97d304cca12947187fd44bca663eeea5a0bbc8bfb094f2edc93522c201ff5e8246c4245bcc7e622] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch64:TileBundle
    (Certified 14 16 (cell 50002000640000))
    (Certified 14 16 (cell 25000001280128))
    (Certified 14 16 (cell 50002001280128))
    (Certified 14 16 (cell 100004000640000)) :=
  ⟨curved gateData51.1 gateData51.2 [0x5a1f598671c5249d0ae215d953f3fb164c21d76bf1fcfcc05b7d40c4719e37eb054a5b1f5,
    0x57fcabdd34496cd2ef4fe7bbb3a3c2ca2101408f4735b2fe03004dae9998e35b1c9fcebb636bdc9c42953bf4a] (by decide +kernel),
   curved gateData50.1 gateData50.2 [0xe5a9017c003aee0e0a1026e8e4a1938bda08bdde6e9de4bc29e460d333ac8ae5e83a20414b4b873903369a4513b648a998ac92c6f6,
    0x88748005fc0ee84e22ccfc63114674bedbd597d13aa6ed54e0747c0d99bba72c10402275fb382a5c9b1672e25f34765abc997ef803d8c36534dac764cc1ea,
    0x46bdafe7eb7003aa6c8666b707c3af08d2c18b408b2608a80ca5716feeda069feed422a8cc0dcfd415c8bcaeab7a2d4a1632dc214b6] (by decide +kernel),
   curved gateData51.1 gateData51.2 [0x10dda4cbe46a537ef0df0d1e70dc9bcc1742e45169fae013e88153185d3b3d9959ad688b7ab55fa6a2ee2ee9b3693d2cd803effa39e,
    0x1555ec2d8005ff9626fccf9c24f0be4e5c469a1f8daf99af1f8d95ec4619b3ce01e05ceba4bb80f09619c2156] (by decide +kernel),
   curved gateData52.1 gateData52.2 [0x4682038e1c4675566e6410c0a77178995e9fb035b560b3fb0ee50da6817812a520e0f7e4214ec6a0ad5757d7a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch65:TileBundle
    (Certified 14 16 (cell 100004001280128))
    (Certified 14 16 (cell 50000001920256))
    (Certified 14 16 (cell 50000002560384))
    (Certified 14 16 (cell 100004002560256)) :=
  ⟨curved gateData52.1 gateData52.2 [0xeabf93e87f0654159a5b67a7fca5826434b9bbc9929034529dd28dcc56d22ea9cb3066be6c707e3b7,
    0x193d6c40fe7d23712dc9c33a1ac56c83476407ffb811062568c79a2c2cfdfb89740ea3cd35a9502dc666aa63e] (by decide +kernel),
   curved gateData51.1 gateData51.2 [0x114194e1dd5c5d2340e1fc8206149a0f8efe99d68468fde6de69e6846e03c83ceebc1df5baef9b6dcca32656c3be63c2b24efb9039a8,
    0x4d49e0abb4c855e8be9afc518a164b9b38087fe63660826c29162ec8768e0a03171be3ec6a85ac9e0c814e0a54697e91baf495a7741ada34d19921ace262,
    0xc6781f5fc5e90deae9216973e4378740011fb69fad2d18356679571204ad0a6f3e8bff41fc1a6e3e95e99a8b9db27a94d5acc4dee6] (by decide +kernel),
   curved gateData51.1 gateData51.2 [0x1358195a66512cdce2cf37c5cd9c2fe377d7e79cef1761104916b5df54a50154effe16f9212b670c87c6b2e2b2af44afae153c0da70eb3f4aefee,
    0x27f91082c5070aefcf80ca7153ad63d656c924201817426f4b5c41db984914b5b28e8d5eff6c7d51f177586f3363e1078b2a8bab89f254e08b625a07343c04,
    0xde7f960fcd1f15f7cce03973c3f747606e051fd626b5a7a2f93200eef3bda58ecce4c549cbf5498a979ded48c28949faea] (by decide +kernel),
   curved gateData52.1 gateData52.2 [0x13d41152d10b685e34705681f269e7e311be4a500161222021c302484634f7333d54be7e281e1b6bcfe082816b7d6c4f04ef774417da8a2f106ae,
    0x2afff23ee0310179f753052a64732cd722041c6a64da6812a3323795ecdc2b88f54ae959aa7c0ec61214ff25e1ade6077e01cb1b378853519b1fbfbb81cadc,
    0x4e56db111266cd0096d947b07e228f9bd0b65e673b3b21b6d7efb547a2840c29b0bb5f44e25aa1ccddeee95f39946bba] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch66:TileBundle
    (Certified 14 16 (cell 100000003840512))
    (Certified 14 16 (cell 100000005120768))
    (Certified 14 16 (cell 100000010241024))
    (Certified 14 16 (cell 100000020482048)) :=
  ⟨curved gateData52.1 gateData52.2 [0xcc5a1f350014a1f0852a4578809057e649290efaff2f7eea457f3466bf311a6a5bd1efd513d0dfb5d28fe105ef6b63baba54786ce4e6ea588936,
    0x1dd9c42eef93ab2efe27d402c7a1c3e405b1dd4a121bbae3d11f6f73b4165101134792a5d0c25b763812654608eb74dba96d47941d757f672e3335873135ea,
    0x363d398ab64841c0fa0a7c591f2b66216d4f69b97d1caf1cd4139e14505a8aea207c110cce166cdfdf539a16141bb243b48c2835eb7baba7dfb17f48b92a40c6cfa7cec,
    0x398961299ffbe446301edf26eaa47d8d92a01ca209f117fba7eadaf8c96e973db6b62bd8c8cd0578a0a8ebabf84ea94d23c93609ed4a882d94f41563df2a5293b486e08,
    0x1b9645d0899803c141104f770ff0ed63e3f1f41b13aa6817cd59afdd90e956caa50a5fe045d88ccdd7756d0f3bb713f7cf74b0d9c36099eaa32f6] (by decide +kernel),
   curved gateData52.1 gateData52.2 [0x937e1fb490429554089b46fcc61956319d3889080a3af8ee0fb3c52e2e4752f0817d0033a4bee8bee3969c2f7fbd0b80abba746eaa626e543c60,
    0x1901188dd85934a577ef4a2caecf66f9b5d1cfc05059ab09de7cfb6e17c881d6118e063a17254cf6603ec1093bfb3b0c959b51af68f9b5141a10c9b4e22a3e,
    0xa15e9c0143f8453c281dc9e7f92be5f7ea0c5b9b793a3a12925d0a1259cd3e9a464fff1f6cffec03c92f3f2e85e72972fa] (by decide +kernel),
   curved gateData52.1 gateData52.2 [0x6f104e14c2fab4d9a5e3626c221ef23f7a309235761b99e2ace5b5e54dfd7b19ebe31c4637af64bfa211c17d124806f2582766f67e53cb8b87d0,
    0x16c213dc0ea98eee10eeeb44f637b8c715f7ef9812c29e22062162f39f3a0e9b3b81eda0d90e6364fdfbb0ebecc9b7ec50efd4d032869a5a49058406edc2de,
    0x57d1d4ab9aace0223fe3005da808e343ee1567eb094b2fd64317a801da08c9be0ae01ce8c3ec230432494912a] (by decide +kernel),
   curved gateData52.1 gateData52.2 [0x47282cbd300e59e2696e90d46982a3b1abbf22eee26392a9a379c8f080d4e9fa8111a3a4e2da0e32f852ca0b56d93388e6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch67:TileBundle
    (Certified 14 16 (cell 155008001280000))
    (Certified 14 16 (cell 155008002560256))
    (Certified 14 16 (cell 210012402560000))
    (Certified 14 16 (cell 210008005120512)) :=
  ⟨curved gateData53.1 gateData53.2 [0x12f86dd0acf68f224dee8a1f000c436ee02364bf7d6a83645bc0027df327144372ca76829db3977f5b,
    0x2a04018cb6e335c47d4a5ffac81c3bc138e673433b1b4b8df0fac7f26ecc9c4dca93c7262f91529008bbd8a46] (by decide +kernel),
   curved gateData53.1 gateData53.2 [0x1451e1d41d48497d6ff88825631dd705b707061d25400e086316dc61a292a1c2c45baa2886ea0e89cf48cafc6367c3b1f4f0e38af66367c945e32,
    0xed7bfbedadb2cc13cd227733fc6365154c83c384bf0a3a11ec7bdc7e1fd091d4aff16e810953373c2f22c4f02aa92bf8ba] (by decide +kernel),
   curved gateData54.1 gateData54.2 [0x18cf89e1bfd513061a71cafb458930de53fb6be13bd5632ca2dc1730a231289653d394ac18785abc5fbc7998e8cf,
    0x194f82ff2668c2c874ce8df78bb180389f35af50bcbb6a77ee2ac93d457b0351f04f8ee9d0b872147ca757df0fb2394de49b,
    0xb7c075d645210ffa9e2b6395468ff474bdb544b7e2aa00a0bf68e8de0ca0b462d61d0017001c926] (by decide +kernel),
   curved gateData54.1 gateData54.2 [0x9e48e2cef77e04b5d3a3c49ab1f3da8ea436f5146d33c1afe242509cf1ab4552a4ab5d4d9c42ca7e415f9472e9bd3b02ad636b2db53554a7db60,
    0x1c2ed964bb719df57378646064e4aa799e99ba13fd71de20f7a4bca939f4cb73f89bb782493a0be8105dee4d6d4f7220ef195d3ce2221327db876fdb5282aa,
    0xc725669ba2992df1f23dc3cc2cf4b040f3ce595f09185bfef47da0b05261b23d08fc86953240def25cc5c70419c802045a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch68:TileBundle
    (Certified 14 16 (cell 320016805120000))
    (Certified 14 16 (cell 320008010241024))
    (Certified 14 16 (cell 320008020482048))
    (Certified 14 16 (cell 680025605120000)) :=
  ⟨curved gateData55.1 gateData55.2 [0xadd3bf1fbba13aea7ff373d2cd23dcd8425c8333cfadf9304122ef2f2e597ce260f2d3170d15039437fd3b1fb238cd9c25af03cc115f7de912cc,
    0x286a6a84d35188abd999ca9f596f406030fd678e34593096b85f8a228f0a3ea90887c2c66d91266a01ea47c2d191bd3698a69,
    0x4064f9e643bcbf8d47132d0a5e6ec63f1f638e1b4ee9cf8349a62fddf7d21d01b4a2a5dac489220b558f4956a56877954e13,
    0x1c67a876ded682d514a33a6747d44a96b184f6abc076a756f04b1764f812f3adcf1255a8067ff546] (by decide +kernel),
   curved gateData55.1 gateData55.2 [0x6d06e4865f3977a54110c65337df51cad7f576009d1d2903640cbd6b2a8b5d0eb3ea6b6b1c0c30d836a9bba32b50a7984b684361dd8e57ff1302,
    0x188a0cc5f034b8f59df349ecad66ee0a88949cb00101838895a4d2ff5cf3872fe38f59e303e1af0bb3f7a6fab149d05172273e85bd9930eff7412ce3c7e340,
    0xb30d9ee0509d17c1baad542b669cbe9c44c375d3b5189205980f6f0a43e4794257d83d03e7ce19c8f9b04355f9c2876576] (by decide +kernel),
   curved gateData55.1 gateData55.2 [0x7e2ac11f6e16e72e0c8aab7d5da7d621605c41c9e0c268265f8d51e65298a003f76e8f64f116a92fa2e809db7c9c9252ae2ca4e8d1c549316cc2,
    0x242a4713b0568e331ae2ee069a1e1f30bc6a060b88a5bd0f66df5ea425e788ff0a8441a] (by decide +kernel),
   curved gateData56.1 gateData56.2 [0x130aa16bdfc0283eb38d40f96079fa1dfe60927831d10628d0744ad17292850978e858221209b851405eb3774cbde178903e06901e498a17c27d7114c982c6,
    0x258ab881de209a7b23a8dd4e518dae2a19aea02844dc506c39410ab59671b82b8f07c884f642ff5d28d55953f9300b8c4bd1ba65d2b2abf729023435b974ad7d0722bca,
    0x204fd77875fca7f2bad120ae1b6b21f96aade0ee4b7417f021fb8f5c1204b570fdbfc82e56b179f11069287c918cd1ad97727fc2a77f85abd9aecb7ee05960,
    0x3bd184998bdd699d7542ab7d9cc904f882c8f4f5db6d1b31f8eaf26de65b06bcbe7168f62220e232d6d9dee291b646348a38f,
    0x1a281f744319c4cdbd2dfd0c1dc4545619137825eb85cd938005ffa3c257ada93e8c6041e6f9376e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch69:TileBundle
    (Certified 14 16 (cell 680025610241024))
    (Certified 14 16 (cell 680025620482048))
    (Certified 14 16 (cell 1280054410240000))
    (Certified 14 16 (cell 1280054420482048)) :=
  ⟨curved gateData56.1 gateData56.2 [0x166e3b4001991399a39a29d4f6356241d2460fa9f86e66e53027ed58c3e0a30f1a855a996275b0aba107b748791a96467f2d64f8147d4a37bccbb9411fc2111ed96d29c,
    0x1e158cc04df44367728b6d2d51ccd49c7e6091c27d80f3a224b2ee6c54ad6dd73e42d0ed815e09c66ae84bc639b5f58f4703b578dd129631c2bc00436cfee340880aaa0,
    0x287e5157d674ea7f8676621427851f82a081b273c42dd89c84d68514dcbe42d88bced90d340990c5ed0b038d815fdf6097d75b153c69ff0f0de5715cf52172466fbb91e,
    0x25048938a9069c4597d6b0e82fa7be562baca532f24d2f409d522951eb715413638fe892577665b86170314747ae33f6c70a652433a681bbd4b61c32fa2124,
    0x45d8ee52f1bbf141da20525833cf045a45164e8565e970d0bf12b6f1e720e5abfd8ed8e] (by decide +kernel),
   curved gateData56.1 gateData56.2 [0x1818b73d257f282c610ec726a73398f304cb7d37c2a26b5e347aac52b2045f7580fa8a6f665365665cf71b984edd23cbafaecb2517cfe74d14cd68a9d4efb5b89ba4a08,
    0x5870018e89fe1e159de3e200abf5a1c6dfbe0c688bcbc8a2c6648e4448283f70c799ec78a5e500827b09ed8e6] (by decide +kernel),
   curved gateData57.1 gateData57.2 [0x1726d47ed6015d20c2cdaac45d0f3c58e723abdadf91551d733ff125348bfd2fb3786a05d34c94a4859b75e78e1e2be89b9f47716242d0565646e62530f8d430e91b3e2,
    0x25e23e55ad2e63a0372819d9cf95492083218c7a4bbe9eafb2fe6aabf7dd6187f1ddc448c93711a49a743d79ab95292c22d62388ad8deea9e015c53348c0d64b792caec,
    0x3177565a74446ab4f92c4e594728acf4168a9c2ba761830b136f7d4ea155ae0b612d601762dec5376c19dc86f7ef91c4a02f7] (by decide +kernel),
   curved gateData57.1 gateData57.2 [0x1a8b16f1f90c475169742ce938c74f941ed6401c13a4a756a718d817690b76c04dd9dc1e2d2be500a8ea2e6ef9e479b0065ee1ba36a3db2c5dc5b2a322f8fdfbb42ffa8,
    0x2fbf6b1a2a918f273ef2b1fdca44b75ef3bb4bec1f57b0e661bb16630ddfdea451752a0d] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch70:TileBundle
    (Certified 14 16 (cell 2000102420480000))
    (Certified 14 16 (cell 3000160020480000))
    (Certified 14 16 (cell 3840240020480000))
    (Certified 17 19 (cell 3125000040000)) :=
  ⟨curved 0x13701e512d85e639b8c96e23d779b4ee2e087a 0xf9f91f8e582cc7c49469bce14 [0x154763ea5e163e154df7690e75d9c241e228edfa96ec04b69fb46a83cdb99a3f8b7d95b2f5eddb2c6524e997b7f8af2234196ed7c5c8263d36cc59c185d220f5d0c091c,
    0x29667b862507218b52cd1684de919baaa76bb214e2f885626b8b4f4da0ef64726fc114fa2288f3afea41e7272f9fc120a92c5] (by decide +kernel),
   curved 0x153ad62b2156822193375e3626635feaa1c7b8 0x10c3491b7e95d242075950e57b [0x28cfdfcc0951d166388f9d408213c72f7fc2aa157a69f39d2ffdbb327a9aee54c2120d2354e60907c3f6b9ca8383e9b8728408c3ac82ef] (by decide +kernel),
   curved 0x17064ca6e12bc2237c4fe0a95386b0b59d8b5a 0x11e948290ec02cd96c4c17c0c3 [0xa1d6cddf80f7ccffa1af2614843f0bfc13950c7030216a0b5f22de9ddb803c43] (by decide +kernel),
   curved gateData58.1 gateData58.2 [0x703d9be98528569488185d3d67bbb776e4e0b4d3f54c69dbf039141dc891fad06a9ab97e3afc0d0978a58430e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch71:TileBundle
    (Certified 17 19 (cell 3125000080008))
    (Certified 17 19 (cell 6250250080000))
    (Certified 17 19 (cell 6250000160016))
    (Certified 17 19 (cell 12500500160000)) :=
  ⟨curved gateData58.1 gateData58.2 [0x2e909be25cfba719c29ed00ef49c4d1a8bb18fa374aadc8887f6ffb3e42e71bac28c6a2] (by decide +kernel),
   curved gateData59.1 gateData59.2 [0x2d3a946c652bbc6f073fc7019ef30c338886be798cdcfc49e816ed3b1d80df1c7fed792] (by decide +kernel),
   curved gateData59.1 gateData59.2 [0x15bbf07720502b571402cc175270c6e593d792846d499c90d0a097b4d68d8bcc522657049081fef6] (by decide +kernel),
   curved gateData60.1 gateData60.2 [0x151c4407ee8b19eedb6515a74234400977aee9a4e3fa1c0ab8ea8196b66d5ef1fa54cda4acd34182] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch72:TileBundle
    (Certified 17 19 (cell 12500000320032))
    (Certified 17 19 (cell 25001000320000))
    (Certified 17 19 (cell 25000000640064))
    (Certified 17 19 (cell 50002000640000)) :=
  ⟨curved gateData60.1 gateData60.2 [0x81cb274485f1b42f62059061bc634712771d34002ab3722b45fb3bc950772eacf498b24263afa57a375299f7e] (by decide +kernel),
   curved gateData61.1 gateData61.2 [0x81a1bed09d4d48215511769c749c39632bda1d415269c836672cae4ccdc6e7c02938f94750d9c9223954b02ea] (by decide +kernel),
   curved gateData61.1 gateData61.2 [0x5106918e13f3e5787c0c2dcc2d072413f96c7b79253a5093967f85f8bcc53ab7926ace6c6541d0eb045e722ae0770c10b2] (by decide +kernel),
   curved gateData62.1 gateData62.2 [0x933c56bea090f69ac83557fded72388ae70b915786bd4adc7a22674af26f2734e2626f2faa6f3c74ba329185db9d0ec0089162d4696] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch73:TileBundle
    (Certified 17 19 (cell 50000001280128))
    (Certified 17 19 (cell 100004000640000))
    (Certified 17 19 (cell 100004001280128))
    (Certified 17 19 (cell 50000002560256)) :=
  ⟨curved gateData62.1 gateData62.2 [0x12e8a4740e546c930154697839cfa30d5ccdb40598bf64eb391ded052fb74b127c646bf27a21e93e1e313ae3371a7d2cc085422fab5a,
    0x34339668b15d3c273cb89a6b54ff43ea92f0d9ed12a5ec04f0e646a6b4af9c0b92235659f9fd3509187e569b7fc642c7ee82c9c54970b635684a] (by decide +kernel),
   curved gateData63.1 gateData63.2 [0x53bc6ffa602dc3d182cbb344aba9394a7db871c5b1344b3c767cb955c679dafbe26dfa702622a573181ab82d2e3b209ec6] (by decide +kernel),
   curved gateData63.1 gateData63.2 [0x27e68e8d9d0ab4c312ab622f9dd97236889c69438bbe64d98e2d6cad3c9e013b5bf6aeac3a8dad16e55fa0fdc3f1,
    0x13422a7365213cfe765683ed4278b613f5b63c0ce703d39f4918f2c3676662212f92686de1dca301761ddbdf6] (by decide +kernel),
   curved gateData62.1 gateData62.2 [0x10f92d0791f315814d6b908ba95c54ee4bdeaffe4d8f9ebb69e616583ffc6f4eea01bc46d44200886806e5a5f289aeed65cb82642f923f360c59e,
    0x33c1d0876aef7b93fa427fe9c25ee743f5f4fc4bbb9de307f0648fffbc1f325ef04ea2bd40bb385abcb7075d7225a05a7cb28879b702ed15956338df65af737cb9494c0,
    0x58e4ebcb6ad2eeb8eff05d7df15c334272fabdf3f07e01286f84692d6e91de550a9f2f38e19fd4c56c7dcac1a8b701e99d22bbe82a40590fbfb4ac2eb742698a52c913824a8bdb6e,
    0x1bd4efc18d8298c52dfb2dd2482d7d518b8bfc57d35519ece3c4758b0001ea47148f90ae8792bc3e24fcb9c2294bc23d3f1332e2bc3daa974349a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch74:TileBundle
    (Certified 17 19 (cell 100004002560256))
    (Certified 17 19 (cell 100000005120512))
    (Certified 17 19 (cell 100000010241024))
    (Certified 17 19 (cell 100000020482048)) :=
  ⟨curved gateData63.1 gateData63.2 [0x1163c1599576ac79ae36e045dbf2fc4208b8fdd7f81db33c6ad155fc79b6dcd1e248207972581e67574656a0a8bf089d39de16294c7bd34225144,
    0x285ac225fe9f3ff491413d6ed055d937d40737a8b43977beef641b94eff17cc5fa5f973be4ba09a06684c1ca3f85af0af70debf1e88cc9a7dda8379d87a1a6] (by decide +kernel),
   curved gateData63.1 gateData63.2 [0xb0df4a98afd1ba077e09b3f78cd6bed93ded0815b55147466b30430208c264a3acc5bd714e23abe26494d10cbf0d3059dabf15853cc44209d3a20aa01821c,
    0x20d4ecee93c81a75ce75511d9f8fa7501422fc8ebd2c8a97b3e13741d734f18b8ba3d437707ebdd6561bbb21fb01deef4d185c9447dc077e2645f1c49db62943b03ee82,
    0x2b61929e3f5dabc2a7d4d1a262c865c3dbfc5a5dfcbd6aff91752849e950f83524ebd60c503993f0171ac54be4c13c1bd2e973bb32a879e9d9fe2592da494dd92fe7462,
    0x955b4195414dc46b49261edd1516527fd10fd394dd9dd9e6a28ccf81c05fb136117d08afa33db16fec2bdf98ff6d54fdc6] (by decide +kernel),
   curved gateData63.1 gateData63.2 [0x80d83418a6adf0d848d7b8da2b53afed13a1f369dafd3741c2f8039d46b88a245ed600733a8bdd7ff064ee18eaa1cc0126aa03d624501c7d3e82dbfeb7ffc,
    0x9a0b82b7ce979625761b5e32f91c8f3fdbd258abdb9135edfde03c525a7a5c462bf2b355a20f5b56f38c48d19b3487f0c8ca1d48d76] (by decide +kernel),
   curved gateData63.1 gateData63.2 [0x2d98d6ba00034d25010a4d1c9658b25d4b2a232c88f71dc0aae77c3cff5b686a41ac2bc3bcf7764592c9386372b7cff73e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch75:TileBundle
    (Certified 17 19 (cell 155008001280000))
    (Certified 17 19 (cell 155008002560256))
    (Certified 17 19 (cell 210012402560000))
    (Certified 17 19 (cell 210008005120512)) :=
  ⟨curved gateData64.1 gateData64.2 [0x28a6abd1f1ffeaf3b2a7a1d88a87cab53ea3f293fc7d406b5d533ff10a6b34a89fe1cb1ccb121cbd779d49f874e5,
    0x2581d9986fef6e93c4e30999d7c4cde91063dcafbb35eade6936d8cae378d3333f8a038d5bf3da72e70fdafd6] (by decide +kernel),
   curved gateData64.1 gateData64.2 [0x2413f62e8543e607ccad9be40fbeaea38d29d8e73bbf91a28257e17fe4afeb658ecbb154374b2e2f1845c0904aeb8ae3770ff,
    0xbd3b57f549c6cff06c1261fca86285206980ba2f99b0c2be59ad505d99945dfd65baffabdcf217fcd5ff9537d418ecbe4e] (by decide +kernel),
   curved gateData65.1 gateData65.2 [0x24df18fe3388d7241ac0799f265477e50e1d555788cda9b7ab884e264c6d294f8362fcf4a9cd9e707ff8164e17f0f0deb539f,
    0x1679a7cd85688dd1a049d75830fa3ab59ea0cda1708f716309607951f59e600dad86fa029eff72054f4a83f43b85d21ef69d171ccafa] (by decide +kernel),
   curved gateData65.1 gateData65.2 [0xbeea1fda247866654d8b7fb2bd288703190c5a2a463d997d3082217ea0e26ef08bf6276550d660bdd3e8e89008f837b5ad39e70fc306fbf056ab9a1ea6f5e,
    0x17324255438f2c3c31bbb533632d3fd560c6a017d49640fb29967197b1ecf350d6dbc71d47ab10590e6a1f41e1528b9177b5dea27e92e6d38c411e12c44f4a,
    0x788d5367c825bd8dc6797fcf74caaaa32b3cfd6aef173a5bb4e0f425977aa3d04a9eaa62fc34337845435a42a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch76:TileBundle
    (Certified 17 19 (cell 320016805120000))
    (Certified 17 19 (cell 320008010241024))
    (Certified 17 19 (cell 320008020482048))
    (Certified 17 19 (cell 680025605120000)) :=
  ⟨curved gateData66.1 gateData66.2 [0xd1517ed00748c1f75543c13efc52d3b07d58176f67c7dc3644698595e600ac2d359e2d3032e39ca7d7f9d54b12b9dbb886da3f7cbdd7950cc3913ab77ab7c,
    0x36d42921e26d176d56896f8feefda1865668286b77d4e5fc5c455f29b562d5e7ceffde5598255f25f567fc03770ab99b71b2df42752b01,
    0x134e8c8e19966a19986e1a42f6063d1554ecc4e96d3a972eff9cce91002cf458aef7ca020db70eb6195c5ff67a07e62d4a] (by decide +kernel),
   curved gateData66.1 gateData66.2 [0x9f2f64e5df82efa43103842cd12e3c3b7c65e7b81209338638d6f09deea8eb0b24980042399e9ef387013e0a21c7bd78dac97f19ff2e91034c00c58125dbe,
    0x20f5e8a47df6aa29f2c598d6745920a3b6e1cfbc366f0c4c60d1079474199ba0f940b9b415ad29ad8bb7627cea2d447d25ed2251a9a812b529cc282aa450b84bf5d04dc,
    0x6fa52a36315a76276d1d61154f62811cc3a46ad852115046f0f5ae1b87e33b946623ff93c010c218624e73e4a] (by decide +kernel),
   curved gateData66.1 gateData66.2 [0x93d5d8150467e513d21b49c890c4d3abc186e2d26729a24cf7376a0feffba9f0686c998061d10c0c4dffc64a6eca8b4631c41e8aa5d4d44aa7edd2d58208a,
    0x3806202fef2cd89647321cd86e03d8608b8e660a01b8f1a513f5334c3f00c3e438357aa] (by decide +kernel),
   curved gateData67.1 gateData67.2 [0x16cc4774d5e4f059726e5a3b2c7fa787bff9a07d4054454608defd38a876b29b0cda6ec22c4ed3a029548e0511a3f11c54807717e5b67fe1e4c4c75ab485123ce6f3e1e,
    0x2092f790c509c93e57fadd5dd798fe452265b97bdec3aabd3ad83e5f8cd93ece05721a94faa5f09b4dd37fced8189218f11872cb2e972fd0611d68d818c8509ed4b6cae,
    0x66099508388bd02716b436c161751de3a083a584a75e98f3eaba068a3da2180d7738024491615678f7fa37f72ca819c2002e944f438e7d091934f53,
    0x194033c581c1128c4508f49a517a7179c511427788b3203152250410d4513740f59b058c54ebac323e211b50112ac19896] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch77:TileBundle
    (Certified 17 19 (cell 680025610241024))
    (Certified 17 19 (cell 680025620482048))
    (Certified 17 19 (cell 1280054410240000))
    (Certified 17 19 (cell 1280054420482048)) :=
  ⟨curved gateData67.1 gateData67.2 [0x105d632ad68e1cb58786df34a7756fa8a2112f3f408b474384c34af716ccc8c2850c5ffa271639bcf8f36ae14e346e09a11078d809c3b69f8cf9bebe2ecb28b57ec6e3a,
    0x1a7ed21b1fe595f876ea93efeb477f86faefd4d990dc35a3b2a0891c3ff6d819cef8ac72fd36ffc216e1f6f85907583e3691211e44a7e632a8f8fc9311846d0b439e54a,
    0x54eaa18be4a1e74293de3ce3dd6e96c3c44da1c3178b65cb8bc5457e122746ec26c3e3cbd80fbee36e1847fc41eeb489f8209c81823c6d6a8185c8b,
    0x69563798553e3f77345d110a6208e0e35d8c40e85f64cef06a6bebfb5bbd097e83b20938e8e24d62] (by decide +kernel),
   curved gateData67.1 gateData67.2 [0x11e39d50845efbb07842fb968d6b3678882cadff78b6e3196517def7c2afc277fe60d91cb9cb4c1c7ddfd2d6f8e420923b0815fff317f953695bd3153e4a6dfad8f13b2,
    0x52ce69d250069b078519b8a462ab1e2c169bb00e520a8b8c8f2766c74454c0678f6fec77b90db092] (by decide +kernel),
   curved gateData68.1 gateData68.2 [0x10dc1eb62b1576b5323bed46ad2b31e883d8209f8fed713bd3a4002727c8563109af4e4bdd99930b62ce3c5ad47b12f47be6cf1aa7e3ad88436aa7558924b49050d82b8,
    0x1c7b5ca4ba4a2d96190acfb45355e407584bf0ba037208c9a2383d25038723780e2ec6edfcda421c14fa7f7d55c57c6b96971b9b67a722bbf56fe842a13a277b4934f7e,
    0x1ace219a2f05d1de80d33a1c8b3f9e72b6936ac128af09793faa55b10bb74bf429b65cb4997f556661] (by decide +kernel),
   curved gateData68.1 gateData68.2 [0xd9d39c58cf894ff61ef03694308957e989b99ac28cd8629ba2c0003cc04ef3d62bc8559525f6303691da1d516da577eded36424d096644506775c09d909d4,
    0x4041b62db2c3af3860c501c6f324e1f42d2e544a99e3e77773fb85d] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch78:TileBundle
    (Certified 17 19 (cell 2000102420480000))
    (Certified 17 19 (cell 3000160020480000))
    (Certified 17 19 (cell 3840240020480000))
    (Certified 20 23 (cell 3125000040000)) :=
  ⟨curved 0x13e3ad07f9da5b885c958771acfa019c4a99a2 0xfbb2b8da5ddde3a1d6c003013 [0xf88e77d52fb270de4c7b33d1806740e8196156c7e8450089696e14ab174ea45ccba2369740fdb40de2051929935ba110e12714145a8bc819c4c5b322f1f3937992cf90,
    0x12ffe86840e69aa3cc0a065e5b9a08b1c6e1fb8c1af3940ac161d2be95ec2b739a3c861ca7] (by decide +kernel),
   curved 0x15ae27086bd19cf0eb6f3f3a6ebb48020b19f5 0x10ebfabfbe35f8109bd8b37c39 [0x1f210d83fee91f35791a7cb2ce0089fed4d8329c0c1530e27f2c4eadfbd765578870025fc7fa7f5d2384ce227df6290cf6e6472f2064a3] (by decide +kernel),
   curved 0x17052f3e14bca835bb18eb72999c4350f25e7b 0x121f5d06811829911b448b38b2 [0x8f4db3954ebe83f671ec6660985c4ea54d43f8930d25329a7267c50b2c8e1e7d] (by decide +kernel),
   curved gateData69.1 gateData69.2 [0x54f5d3eab1c57c210cd131ad34e799c9ce7c36a64212bc9524649b3caf158f9b992a1f621c17413b666a33cf6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch79:TileBundle
    (Certified 20 23 (cell 3125000080008))
    (Certified 20 23 (cell 6250250080000))
    (Certified 20 23 (cell 6250000160016))
    (Certified 20 23 (cell 12500500160000)) :=
  ⟨curved gateData69.1 gateData69.2 [0x55ea78dcee0176f8defcd69a57b78babccd11520a80102dc1d9ee3cdffd72b5a5ce6e946b47d72da] (by decide +kernel),
   curved gateData70.1 gateData70.2 [0x51657f481d0cbdc6a650d6b32634c498153beab2c25cf0805c96875c64b50210cba65fdfd3549e02] (by decide +kernel),
   curved gateData70.1 gateData70.2 [0x1665f1f0a2c63143702fe2ae84aa9ec5695e2f06f00fed9e8ef5fc216e6ca64af52335585db8f056] (by decide +kernel),
   curved gateData71.1 gateData71.2 [0x209a94c744891d924e665bab7563d6bbeda7c8480e6a2be485d4a520577dfc589790055fc20c8692ff949df12] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch80:TileBundle
    (Certified 20 23 (cell 12500000320032))
    (Certified 20 23 (cell 25001000320000))
    (Certified 20 23 (cell 25000000640064))
    (Certified 20 23 (cell 50002000640000)) :=
  ⟨curved gateData71.1 gateData71.2 [0x77e662d8b7f04745c04afac72f2cedfd8a19e6799aea57cbd15340cefaa4e7471c399f1a1b968d4861ada8d4a] (by decide +kernel),
   curved gateData72.1 gateData72.2 [0x78651c990bcd75b21db57dcc54bfc9378d3e1fa73b542d5d088b173414c02910178b0ce80b36ee07309c6ce22] (by decide +kernel),
   curved gateData72.1 gateData72.2 [0x5cf975d7bc77bb770fe51b8e5122a18382d87caa9b7547964d2cd7e888ef18615f5b0da173b1c94496c12ac81006044c406e0dd538a] (by decide +kernel),
   curved gateData73.1 gateData73.2 [0x8ac923bb30a00fb835c5805fab181081ee7f4d1da84b8ac1e0aff4fe883d6e47f85d9a4df80fc996b9257e74e339c447a7e279b6c95892ae0e56] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch81:TileBundle
    (Certified 20 23 (cell 50000001280128))
    (Certified 20 23 (cell 100004000640000))
    (Certified 20 23 (cell 100004001280128))
    (Certified 20 23 (cell 50000002560256)) :=
  ⟨curved gateData73.1 gateData73.2 [0x1a061c86c023d82c5192a46b16c24ca841834de94d398925616a0f499f870a0814b5b6c45991f8b58b28661289f1e21c5e82d23f102479405764a,
    0x23442c18ca0108c0d6f321bbf37b001d2e79a161e9664bebcad8c918569f1e075a51bf44f1954bac7e300decdafc247eda71a44786c2e01c2a3fc8da24819b8735665a] (by decide +kernel),
   curved gateData74.1 gateData74.2 [0x3300a1472087fe8ebc93fdd0e9304dc14f7a15476700069b4c1ef69ef83d6d5a60287b683cd6e4a8d46e8a15db909f7b6e] (by decide +kernel),
   curved gateData74.1 gateData74.2 [0x34eb9659aadec39b74ac840846e2764e66b586242390bc33fefd55084a3f4de7c8c0894a31375bbc1fddccea1c0ba8a648f65,
    0x14979d8fa8ab1f4327bae099ba55b6364e021c386888df713b0045cd8359fc58fc1019dafaeb98da0c8866fbaa159060e] (by decide +kernel),
   curved gateData73.1 gateData73.2 [0x12f1855bfca406d2f8c7f5a867b28dbdb5e6e1e65fa9dcf4dce51ddcc3f41af5e8c2a6b8ae63f3cb7e68527f839ffada278ddf7cd6efba4395ff8335d7bc10,
    0x3b642f4a1b62b5f750367cb0072a4c66e81e6016890898378f60531a116be8ae5b7167ac3c51c00fc831845b208cc8822e834403333b009ee1146229e8b86b1c063a0bfa5d5f4e3a,
    0x6997eadf476074591e477c9cdb1c75bfe15817cb251d329aab5163411834b11a90493a13a716d5a78e18a7c489aff5d636542d5ed2ad0aa74da207caf14a87db44188381a6bf54fd2636cf7f6,
    0xa49850717623452162829a2dac5ba2c5b5e9d601368de16925c16523efe5ac05ffc4782a00bcef2e5c8b94c7f5d6f51dd597f77ddcce861af57dda5edba5f75344168b0e5170aef8fda29f002de85cf66e,
    0x33de0bf727a75b248603fa74ee20a5fd66adf35451a5c26d6317143017763b0283e81ff30b3bee2f0d39f31989df4652032d4c60200a9ad9dcac542c76eed8aa89726aa] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch82:TileBundle
    (Certified 20 23 (cell 100004002560256))
    (Certified 20 23 (cell 100000005120512))
    (Certified 20 23 (cell 100000010241024))
    (Certified 20 23 (cell 100000020482048)) :=
  ⟨curved gateData74.1 gateData74.2 [0x1372a896b9aeeaafe4866f2175e24003e0dae8bf87e0a2bccfe8730a7b177fc5513a52929f15683f28385e3afad998d4ce489ca224155916cbb02c4293b6a2,
    0x7de951d8a12ba9d90a1d6eff8310314e95db99932ff202683654725c8ab23969dbc7f1517a91ad778720c14ffaba5edcf6c888570fd5e3a4257cefa7c7ccff43,
    0x10b544cc4d52b885018250edc3179b34f2a9f29e155e171b4cf0ee077adcde3f059827f0cb68ffa3f27ccd2c1ffe966eb2241892253a] (by decide +kernel),
   curved gateData74.1 gateData74.2 [0xd0c06edd8a355a71cf736ecdccc0e9a4ce63cdf31e8cc2d9755c9d1f16b14d0ad128f75669b6dc0aec587a4760db6d82f46c08776744196ce583e2f798ef807d9426fc,
    0x228fc2766541fa5eb69c85351b314ac86aedeb71d744d1cc4ce6ed2c448eda05f0054e3e273a0827523b103bc4f402e48b23f6ec410eb09ccd116e74a717b50056d06b727701dfce,
    0x2fc78072cdf2cdd69cee6905fc7b8f87de13191dbe5d9a345fc4a0074a847fc81191de11f8b3e4ab3b934554b7fc6f944a37f280babd74de42f400b843a706878bd6fb850765fa62,
    0x115295631dca1c8a4bac9d1b90e89f46e096b79c6e49229e75ca236669809a35c7b7376a2d6a83b2432c83dcbb3e67cc78608208309a7f9c0b872] (by decide +kernel),
   curved gateData74.1 gateData74.2 [0x8909e1309bfe525343bf5e943b9917f3d144f365d21f1060db8cdf036b3a8839bac3a418a1df7d98646a64ccffb0c3b0249e39e09b99e2a08e13285ed90ecb1e4f2cd6,
    0x1facecb24f366e3070c300664db55dd445e5b121f854ee24d15fe8f1c8b3493c7635e96b13d3d1083272e148cc8cd6c90e3afeeb91b909751ff67b32fd52aca3b5453ba82fc9ac3c,
    0x5f1ef56769b326e94321aefbd1cdfa3482a5eeb0eb1fa3a1d12b1e7840da29bc2bbccb722d78ead09020970e555062454e] (by decide +kernel),
   curved gateData74.1 gateData74.2 [0x18badc90c90139093659ed20ebda41730bf5135eaa3d0b8fb27f5431e001fe51af6b08645926b6563dc86978006f5f0aa6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch83:TileBundle
    (Certified 20 23 (cell 155008001280000))
    (Certified 20 23 (cell 155008002560256))
    (Certified 20 23 (cell 210012402560000))
    (Certified 20 23 (cell 210008005120512)) :=
  ⟨curved gateData75.1 gateData75.2 [0x35f5ae993a22bef954d936990750e966e9c923c8cb3e7ae4b98ac4ca1d05b2cfcef489e27f76c059257ea0b071b0c5eb9b403,
    0x17c294f9e1edcd0eddd9dea66c3ea1db6dda03a6aece6130c81ecdde116e389dd341bc10f0fd043bcb4dc90e52f5611a7a] (by decide +kernel),
   curved gateData75.1 gateData75.2 [0x13f4777dc1bca7747d5cb7cf9e5c2a63305e397d5a78b21b52ec386a45f117b337be2bf878666bc1370181a6cd4365afb564b215becd20fc04814d2a2886d0,
    0xf4927a6aae445dd1bd2739e40c34fd3f0fcdc366dda3f41e7cb7a9c5ea2cd253db9522323ff267cb84a39a9859403410dedbaade10e] (by decide +kernel),
   curved gateData76.1 gateData76.2 [0x29a178c53e050afb748ffcf569259b4f95dbf40e7b3929bb86ecbc19adc84a87146a050e371eefc844b707669ab3d5da99b504276773c3,
    0x4388221be1044943ed5d0bef0ab3bb296d98d937293481e89b615d80813e6762b3081a20f8209a556042901b552467532d13144ac622c3,
    0xa024cbc15b3387a0d124bd9a87314d75895b24c52f69c03ff28eb9c0f8ef9f29be2bf9b250c585c426584d7a] (by decide +kernel),
   curved gateData76.1 gateData76.2 [0xe21ac71519774f0ff4c40a8b4ad01ec0562609529dec744498327f4c6c1b826579d226cd03f604280479c9dfc115b13d84763c550eb9171886f86fcfb3c71922ccdc4a,
    0x2807017917033071071bfa23c4bacd8b9faa8c9d7d40b677262de8e571be44ae0dd10248e4d91f05a9065df8b0343d6e580d8a7f4284b74f04d1e43aa9526176d2d435733ef9b07c,
    0x84e312c3f7f3b9ec4825647584dfaf238e4aeee8f6696b36cc9df6820f38c237eaa4807fae11d59835c896592e6a8ed866] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch84:TileBundle
    (Certified 20 23 (cell 320016805120000))
    (Certified 20 23 (cell 320008010241024))
    (Certified 20 23 (cell 320008020482048))
    (Certified 20 23 (cell 680025605120000)) :=
  ⟨curved gateData77.1 gateData77.2 [0xf845f0fe071eae4846ac64a0ad665397b32b4242d83539d640b7fba5b14982c601d8b021c0492bb3d764558ccb17bc07a77a95f25a2a5d9344faec947c7632b17b9768,
    0x5cd39951e33d2a3582c9d8e4215e0a30bafbf3ae8a7a662e4eac72ada4f329ce82d2cd57b67d74f3d8ef27437c028ed4ab363bb0efb41ce7197b46a2185874ad,
    0x1cd6cdab233a44d311b8cda0eeb40b787106da9036d3d32e1b3b5143077bef6e323f31b4eb31200de14928c2eecc3887300966a11d52aca00a746] (by decide +kernel),
   curved gateData77.1 gateData77.2 [0x8954339ba6e00c427aefa26d04aaf695680d7274652eb643f109fe534bff5ba57cea4ffccff3aa90e8cdd0b501dfd3847e3e7a1d8c07ac5446674fe6d28bf904201116,
    0x229efc06cb1af9ffe37fb10b5d3c56da2b20ca1ad501a68036bf0d4d20a95c395735c08650745c2ff881dfcaa2d0a17cb0cdbfb4f3956fc9cc7ab1f33e35aa1f0146001cb8580a32,
    0x889de58e1b828ad59a12237f1bb4346475ca58ebffc20299dedce6d91f41f8c12ed77a85f367398274410bc4f4acd6e432] (by decide +kernel),
   curved gateData77.1 gateData77.2 [0xa2445ba0efe03dc4820e6fc7e67be26b92be670bafea9abbac0bc72331e48810ba6757885d2a359dbd25754e4ca83907860e754d9ec41aae8bda99acb8814d4b60edba,
    0x3fd09499ae3c7fdbefcd2e2cbe405e940a0558ef2ff08417bb643c191310c8503861a4752ab19a02] (by decide +kernel),
   curved gateData78.1 gateData78.2 [0x172a87753da8362b9667cfd1aea88df6978ba651b608be63bac03dfb795fbdb8f44f813e858f77164b8e80e0b5fb0dea2a6fff3220209c9b846aa3c6a00c3f3be64d071d3854d134,
    0x33c05c70fa7a1b5cbc61291cbda6b0a0e8122c7c3590fd4c6b36ecfb29ca9b41344eb8949a627af925e81461e67f2705d611145b2f8b974d94c3e3cd54832916cc6a6c4c8ac3668eb18cf3d7a,
    0x32d7c47600d0e81dd0ae41e8542d1a6a92d87e8e189335992a1455000c8841de330c99df5379cad9db6b6264cca036b387b2240efb81a188f970978991baf6be8a5cc522f1effecc,
    0x5488e77b4499cc24ec2ee06c895a5b160fd68b816edc9c5b05831df8c8a974bfe7a5491ab773358d08c0c72f82ad8b6d5703623d2033a3,
    0x14cb844e5b0cbb40903cb7e132b50e7d942f60de75d6f7e64abbd692294722] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch85:TileBundle
    (Certified 20 23 (cell 680025610241024))
    (Certified 20 23 (cell 680025620482048))
    (Certified 20 23 (cell 1280054410240000))
    (Certified 20 23 (cell 1280054420482048)) :=
  ⟨curved gateData78.1 gateData78.2 [0x1922108ad0c7837172aa8ceceac8b4f5396963a5413112075d64b04b9c391937f134301ccca3c52a7121e99a72fa2a65c9cf62e7ed3be245c694f7c2f60be0e97ebdb49fe736c5c659484046c,
    0x40ffcdc1a5657ffa4ff04eed3a9cb1c8836bbf3a3cc0083189396228a1baa0185f44d205678a1b84cc65956a540ac2a5bff5aee59881163c9966c7ce364d03e97ac552d55e07b77047005029c535c855cc,
    0x292b108fe592baf7694a630b840b88b1f74e79e69541835704f8c7834fe11b7c53bc6887ada0d26f68c9991af443bc4d0250fbfec3b1fc1751b6e9cf7c12f11b8ee9a6ac7edd6426,
    0x7a34083dd426d1fe212f8f6c26214b0f1c9e9a0de0fcfe60a5963b4113c8703f4fb3e77d997ea18b8e83e7046] (by decide +kernel),
   curved gateData78.1 gateData78.2 [0x10889b65109cb30106c2213485c93b89c3bc22bc77e786c64b74ba9e8ff2002fc27cb569b2aee15155e36e90fc9ef25a98f7ebab05cd06f74ab56352919db2a0f05a330125114a84,
    0x2d9dedea39766e2d3579fd379416e4c9c9080fb7440b32ac948267f43206c021dc82651653bab7fe] (by decide +kernel),
   curved gateData79.1 gateData79.2 [0x1988a39995b10823b692141b1ff8c5cb795409e4184951828a2aa485e088b3c5b131ce4c8c3a30b30842bed2cd35d67155fee3bd3b58353194e4dbb4b3ea02f750ae6cb1ae157f65b1b94cc84,
    0x1ea8903bfc36dd963957be08e3eeb3cf08a193f53460efb52237e8c7e591916c406b82a258a56ecdfe48b476317c2e365d8d3b7ee46fe4d193e7f5a679f539832823b176ebf48910,
    0x4f41a1a4d4af763edb499977adb3eda1deb817cdf37546116d0a263b1a51c4f67fc2f6958459f7b908406e71d1d8ccb4c95368715e9fc736d7f9de9] (by decide +kernel),
   curved gateData79.1 gateData79.2 [0x12a401f12efccb088c7575aaadb2e1e172a64bb4df97c0741b998cdce40dba1ea212271ec0fe529e5889341edf6b83e94324a9cadd53fced15b8bd19b78764b11f8aa18b9ffc3b16,
    0x1c1a815c438a151ce709e519dc8dd23a9e05561dbf576e0c66fd9176917b4475] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch86:TileBundle
    (Certified 20 23 (cell 2000102420480000))
    (Certified 20 23 (cell 3000160020480000))
    (Certified 20 23 (cell 3840240020480000))
    (Certified 24 28 (cell 3125000040000)) :=
  ⟨curved 0x46a7ad7ab3d6ad76b4d2fc16531494ddcd4c90aa5737e24635 0xfd49dbb40b1520f9db9b29469 [0x14d2cfb5c47f414963638c4f1d9d050cb81c8ee9a87d928b46f8787d489af96681837bd4c1543ace17e8484f5e590463568ff72e15215017e819f6d8f3b9d8463d3dc56d643fb2765cb9cb540,
    0x25c341805df6a38ef108ca9c1e9cd55121dc946fbacee762f1df7e9a8a2ae4b75cdf2372dcd89c00e75973c5281f8e6cbf9e721f4dd8dd] (by decide +kernel),
   curved 0x4d037a00a4fdd5486623a5a4782af0cbee8fb249b480efc12a 0x11115d36d195ff17814f12e76e [0x46ca3fc6c064e920ba747819d4e8bfa59a314e51ca7c700320aa3d049518f21e81ca5a481be673dd13f5e2f16e2c517a8676c1462eb78a0351ce281388d50f3613e0c68bb] (by decide +kernel),
   curved 0x5361d1629e0686f73ca39eb18ac2a4640aff7ff2af60d967db 0x12521a7b3e4873181923be1807 [0x9e824bacfec5c6ecfe33914430c7214502f88f6837d9b3555f6e65c19a518ee90dfe18713] (by decide +kernel),
   curved gateData80.1 gateData80.2 [0x3b2c841c07a95b389e14ac32e3168652a8c8844343927c6f7d64238e4c3a8feec87429a5df446c6dc27173372] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch87:TileBundle
    (Certified 24 28 (cell 3125000080008))
    (Certified 24 28 (cell 6250250080000))
    (Certified 24 28 (cell 6250000160016))
    (Certified 24 28 (cell 12500500160000)) :=
  ⟨curved gateData80.1 gateData80.2 [0x37e8b1728601438858249088485ae3ead213cc1d0eeae5e4a001836b8d79a8fd78308ffbd2ff8f1e] (by decide +kernel),
   curved gateData81.1 gateData81.2 [0x395b929b8c0833c6d41831c9c4161a27daf8f889e3cdb39176aa522e3dc7b540d98a4dbaad93cf72] (by decide +kernel),
   curved gateData81.1 gateData81.2 [0xb86796595851b7f199b081c4b433c0920ea9c37b5db32c786f8bf089e9ab15699845b9172c3ab446bb72541e] (by decide +kernel),
   curved gateData82.1 gateData82.2 [0x6d61b6f70a76f16e0f8743ad4e5a22e7798bd796592ebeda26f2170d1f32106461165746e4dd2c26bc57840a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch88:TileBundle
    (Certified 24 28 (cell 12500000320032))
    (Certified 24 28 (cell 25001000320000))
    (Certified 24 28 (cell 25000000640064))
    (Certified 24 28 (cell 50002000640000)) :=
  ⟨curved gateData82.1 gateData82.2 [0x79b6f534dfbba2d2897f0b585501b676ef98749de69d8b3acd63b862ef40fa5afdca96773e75d6bce807bcbf07237b7f9a] (by decide +kernel),
   curved gateData83.1 gateData83.2 [0x7a02400653609a25ae5045bf4a731c0cc5c63ea7a3ec7949a8db5de457f4ae597d66f04ba8dc6e4551da4c9c1c563a2ce6] (by decide +kernel),
   curved gateData83.1 gateData83.2 [0x3909319778c3e19cd19c901c7be203918e428e73280988a78bc19e6e03c2cf5dfaa60aa70d531306f3763f82303a00221ea3d075dbb90bac92da] (by decide +kernel),
   curved gateData84.1 gateData84.2 [0xad753d1ad7477b41a006aa9ed3f5d6bdefd00777814e27b064a67c1e5825a3848bb991ebea36eff26c3943bfd0deb9a97538ee30cf67be0c5dd9a0ee219f59ad22b596] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch89:TileBundle
    (Certified 24 28 (cell 50000001280128))
    (Certified 24 28 (cell 100004000640000))
    (Certified 24 28 (cell 100004001280128))
    (Certified 24 28 (cell 50000001920256)) :=
  ⟨curved gateData84.1 gateData84.2 [0x2fbbbc15ad512f0a5d9358a84b0d41f2958b849a3af54abad4a560e8352e92bdf8bf0e1d857ed893cfe5c8431b9a66f33f74cec7960a7268646b19bafb6be4a643fb27c,
    0x89d8815637cfe4718804714ca3be4f8537f8efdc4fd4a8fefec380cb6cacea29c9629ffc8fffc5bc50580c81dea7d501dcef560b90abbdda40058513362c61db17dcecff2f28132e223e03bb2] (by decide +kernel),
   curved gateData85.1 gateData85.2 [0x3e3746683c12c8fe9dc1a263eff777c2af880fde95f2a1ec50784e6c888302cdef3ac4c4d64c26da9e30a26920fa3b7e1845b559e393d35ef902] (by decide +kernel),
   curved gateData85.1 gateData85.2 [0x1dbaded7e29ecc83f23076ee695f6f7eac7684753998a445426278ef5d0ffcdf8872789a5b72dd8919dea1da89ea33036f8b085968cf8b149bc7a96634935a,
    0x1322db0a3c8c0857b738a32c7904fb390b4f15cd7924cd76ceeb25b0f7a69d84f373f306492f2674c050e488121f22d95a0e09f9073a] (by decide +kernel),
   curved gateData84.1 gateData84.2 [0x1f160832523e1735ff4a5d2228e40566c0742544c693d62f45db5fb0114c6799acd53f17aa53be0b2db5e321a725d98978df4875f568cd824d214b598758db9c0f86258,
    0x822e08139fb6b9bfb96695a04ec70c07778e1e881fe05ed7dcc8068482525e23c3c7862973f20fa45901222bba661e528ff583acbd359c096e658a64c4c956c1b7a7813a848c64d90ea2d44a13d22de21e,
    0x1f8b7a2d511a0af94688a3fa82681bbec6716a00aa68cf7d0ad6389a78c0c8d8a1af490b711b1e46a21d1826d1242d485e199d11bb531db135a8fc6482ec42] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch90:TileBundle
    (Certified 24 28 (cell 50000002560384))
    (Certified 24 28 (cell 100004002560256))
    (Certified 24 28 (cell 100000005120512))
    (Certified 24 28 (cell 100000010241024)) :=
  ⟨curved gateData84.1 gateData84.2 [0x161e874a6b8e06038ed03b38f2366ce4e47ca0410822e443896086e29777a27db806ad91caadac693b601314d2da9b656d9d042bd32075762f06e44baa060848cf1a9de,
    0x442d15499af866f2f43fde5c2dc0d513139b932e82859cb8f2d2ac983a59ce3875ab97fc4dc94a1de41a9aad22c496dd1d7704c5c0fa47babd2d4e3206e6c47ddae73c7b4c73fa63e2626a13a,
    0xfa59a729ace1fedf46e109b442acacc6f6f249787887cc4637734a388967304bc2d417131d23303b26f41fbf0c1a336b56ffabb897c39ba343aa] (by decide +kernel),
   curved gateData85.1 gateData85.2 [0x16bada2d4ada64fbf819917ccdd95ee0680b63cdad1125eee112c14695f3a1381b3e4e96c2d3224f66250ab35fce6c6bfc1519e746c9b99d077918b07ac7efe495f21ba,
    0x49a4e94de6bd27bb2afe0b95abecbb46e0c8f2a51b1e80c396121f54e44bc5961b81009ac5ed57248846eeacc539607b6209d74b01889d51bb0aea3b2027b02b4da4cba32f67262e59719e58c,
    0x11f8d7d6c79681a21a7a2684f2b923e8d38b7f030f26fd0cd1fcba218572235a9db4f332a7f347e7338aed1268f1133100ac230aff8efca6d09da] (by decide +kernel),
   curved gateData85.1 gateData85.2 [0x8f732a10b721fe1056bb00925bac1cf50c7ecc1a7497b8f1c3a80d70782b5813c3067d458ec5273c42f321e82b1c1b10ea6054bf58cbbed747a9bd2546a3f21264e540ff3e7beac,
    0x22cab3a7ea6499ad5f15d02896f37ba6ff8ebc0c55598e81e6b2cc44a6c70604ba4b3149e072221106f226a1d1d2bcefa1eb701eecf8eef9ac8f919678efea598e81970471f81211cf26609de,
    0x4a8fc6042382a94039a623fca1829a47f3ff9b663427742118375b2061952f65095dbf8cea7c90a0817bd94e71a90f3ad70cf18ea61575857be2c9ee6628e21bea5342369da3f5c8bf59b000461105a694,
    0xd5ce56de5a407fd5c653f7ec82f6c237709dee8058a5dbe0f25cc2986e211a5aa174b630c411e31b812d5490de3587df341c8b53adfb2dba21b70bdb47dc35d9fddf739a2edbcb97a5f99c5d6658ffbf1adf4dd5f541ac3cc592,
    0x14f4c4c919ed970048ecc6ed2e7fd51544076d1d94e5dad30c5f43252e792c96a6fbb0ae3c29ab89b888b54541f0697c4c22663d319f74048be5ab2eac6b7a] (by decide +kernel),
   curved gateData85.1 gateData85.2 [0x38089904846b65c4814367dd694396040cc08a60ac09eeec91ab626f0bbf79419690e252690f88f3d6c67adc8bb9d40751faca95915e6b1e05646f89b62f54a4435e92bc64b9b2c,
    0x1f6fce671bb2dce261db6d16c3f67e8c3cb0ec5cbdc060a4c0b6d1a547fbd0f29ff1d85b4a01c2e4dc241da3a6d5a08c829583ab7eb4214bf20f4bc8e0e0466472accb1c87cad9e573e71c356,
    0x6659ab659295a0aa6ed4e4b21b3757b6dff94674e2a88bf94af075967f6ed2636e0c7c5332ca761a30f2a1353d50da134086d5f8bba] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch91:TileBundle
    (Certified 24 28 (cell 100000020482048))
    (Certified 24 28 (cell 155008001280000))
    (Certified 24 28 (cell 155008002560256))
    (Certified 24 28 (cell 210012402560000)) :=
  ⟨curved gateData85.1 gateData85.2 [0x18c9d2f8e37146975b1452ac0e213b1cfa3660409c3f5079eda49c7df0a76769a3e2589c49738dc803d631e7b67cff339cb818c98cce1aa0d8fe] (by decide +kernel),
   curved gateData86.1 gateData86.2 [0x3c354fc0406045d57a7fc31b235b7de9b734432ab3955ef5e4cfa26ca3378a9e44ad62c8c0f187456b6f6d6970cb75871229b773681ff3,
    0x37202bcdfe93b3e29f374ac8f327924d3f838b197198a1669a66b4fbbb591378b149e0830c6fafab39c462519820d89e1c4ff4adde] (by decide +kernel),
   curved gateData86.1 gateData86.2 [0x21faec96b8b799526afd3607f4645ee3768b425275e744d489c2d5b067f73eac9df1697aeb4d299e6ba53d947ac6683be6bf0ed97a983a7af8e78a01fdb47a86ede4230b6fcc0440,
    0x1a0c952d1273a8bbe5729ded3c4ceb8846cba83ba38567f26f99846a627ad0c640b848c3752467c581e3bcb366a240a0be70031729da4a70bd9714e90a9456] (by decide +kernel),
   curved gateData87.1 gateData87.2 [0x22f425bc0546141798921f23426790eff62258e55cd20376e579d66bf69b3585b9315e183d7adb624ce2556dff72b0463b8abe8bb085d7f7a29c3bc7a59a33dc76292c748ee42b98,
    0x719494b61eb518ecc6ca103872bc1d9c7156b708e9bbbc56a44e3dffc79c9620ece89ddbe51e982756af07495c7a21a2e37bd2b263780ec3b62db976708861d3,
    0xd495f3ebd489ec8496d12c490ecc935765bfa353096bce46eecda38a3fa9c987f893240d74caedc65352d32a711a1f3fb2] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch92:TileBundle
    (Certified 24 28 (cell 210008005120512))
    (Certified 24 28 (cell 320016805120000))
    (Certified 24 28 (cell 320008010241024))
    (Certified 24 28 (cell 320008020482048)) :=
  ⟨curved gateData87.1 gateData87.2 [0xa427555c2b2e7f6f9785d26cdc62e986f1ddf7532b42a955f71df687de42b964cbd80bb3e02d09a5255ee490462de6f9232529c11f01b8c06ea75991cbd5355d335a3df7158d978,
    0x2899fc446a8510e0c73eea741b06630fb90ebb45d516e118962b1380e3eb8e3453e612387034757dc494ef97d54b9650870bac1cfa9cef02728ba1cbdae5a175315484049ea9e867c5222ac90,
    0xcf6580338f934d0e46d679e6970aa14cf23091e00a3bd88b0cc0d959ef901ac9da7b4915043307845eb6bac5e76b63b57d754d011d45c0c39742] (by decide +kernel),
   curved gateData88.1 gateData88.2 [0x15d29a77fef9f2c44e69f1197505e81d225470e79e1703684a73fdd1305663d622146aa803bda56a2789ef7ceb2593dea94756433f368ac00770bd136c3256bba8297b19952ed6ef24ca217ea,
    0x933112b95fb2a2761b4fe0aab8c3c91ba6a3954718bea35dccd6a9b89567a2cfb8eb952c50c951db6fa06c6eaf5ab9cc3b77da2f3bf22b551f37722fe1a0cff6e504a2a1cea6e4e715,
    0x72da2151ff8c38bc35ca128645cac3cd42368e28cc2950cb01a186c3beabe6c05de9beb6e96f1ccc738b41a10d01bd5bc66c7011ec1dd720016067c3ea132257,
    0x969525d3efc0b6798973e9b69df16efc3045d8225b395533fb0dd1681cf9a83737b8d445600cf939033b2f562] (by decide +kernel),
   curved gateData88.1 gateData88.2 [0x35df93b67e953dbad8b4d336e6a153ef74e9ff23bcadeaf438e049ccade6b061ec608a4954a8656e0f9a13382c6c61c372b40ffbe469e6b6ea940dd3bf77580a3ed1836438bb492,
    0x313588642025383e3670ca9e0680e57c3fe0f6f3567e76ec616bc9348dedbb4153d8b3f2b09a6ffb987d89d9025757000cbc0ddad959c6f67abaedfd035d462007e4d0a093c8176038a983a2d1b58fc780,
    0xb810ab5d37805624beb63ad1191a1d491c884c47cfd66a4e4d0da4ed2063c26ad112cb50371b54636e2b4cd7126b109699de9f49ad7f42375a5a] (by decide +kernel),
   curved gateData88.1 gateData88.2 [0x7d95c1faff4f7eabca0446854f96d2c73906018e1df77269a8f418570005cef2b46cab993827d8796bd78955d8d8d2952873bbbe384581b05eddd2809689662496c6e97c73da006,
    0x1de1d5b086f473a16fef666b9804d491c8c0cbdb592397ca47eaca3abdf4820a9c1063b8dbbe123e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch93:TileBundle
    (Certified 24 28 (cell 680025605120000))
    (Certified 24 28 (cell 680025610241024))
    (Certified 24 28 (cell 680025620482048))
    (Certified 24 28 (cell 1280054410240000)) :=
  ⟨curved gateData89.1 gateData89.2 [0x20e5cfcb08a5890a4794a7cc3263a5a4cbe3971745c3441dac9a432f908735b38aa0f358b52c9f35924e050fe3e5e0c4450b68b583b0ecb741a124902ec77f27e122053223583dcfedd3e9081ccd5a1706,
    0x4804b1b3242a155cf75c764fe01a43b198b2b6173ee02084e6d1b9835c7f965a0e993cadddc735d10985ffdccddff9aa36879b0fdb07a01ccd6c811bfb6070511fe7f1920509dcfc3ee76d994c4cb4a7559665f8264,
    0x690da32c5f3bbc71b11c1a9796ab297c79a9e85ec5ba7e45d34e3ae328ffc826c65875e6ccfde93c9fbd0b8e6119cbfe0199c7ce92b2d60f2fcc4c039df07fac53fd97756dd72ffbb4a0fc12834bfc9900f0c181cfe,
    0xdb7f522cbe2b8f99dd2fd7c4b4747288389b49f0dfde3fb03c2db38f952a5f3b63de92cb29b77dcb37938e02d4d993293209c729aa33bc77f9735b9fa29d1c24ebd721bafee94a42eb,
    0x12d5222a5a3f633db473ac89b940839410ace858eb89428442214fcebf2de421baf1956235ee8a90bf7acf22a977a919878a1db82f0a] (by decide +kernel),
   curved gateData89.1 gateData89.2 [0x1d978f6ce6b1ab7c2979b771a6a36915ac5fff10a9a1dd2a523645fd72c3cca328ece788375d7b024510c99429809a6393cbc9f0807742159588a328375c9432bf53718b4ccef341993514ce33d975029739bc70aec,
    0x79ce795b8b532bff79ba73c27fde017c954c891a74bd20d5a3d0457129ecef60378ef9c97d27cdeae534dc86c00120c5c441b329dd19e08fbf1624ab9d28c9f7d17c1bf751f5371ee77510b31b7df73b177c5aa387d612a61a641af1c6f5e,
    0xb4d4201177a137edc79338fae1724626d337d9eb63a1139095c092b3510651f48658a5a206e7557e15c6239ae55b3a26c23b2a22bfe2889da22122e07b944bc0d167f39b63b007680bd6384038bea78cba7bf4e9fdd5fb3c03269bb192a34,
    0xfdb1c3d010cf317a8d4926563a902ad5b9e5e34b9dcbdd5da2f7c5b5c4888de7aad3c6c391361f72f9cd9cc39e9c33a5b61041f9fbbbcfac455be31d22cb3a00bc7e3abfd6cbd10a92224632e39,
    0x5733fc6f2837c28a4deca912d733e9167f2a7329033a8e56379257a5602c441281c381cbf47f4d721f2fe9d3a] (by decide +kernel),
   curved gateData89.1 gateData89.2 [0xd7183cd5ee68d12d40084c809c3ea1041da9118962c96af4acf25cd65e9fbdf1536bcfb1a31c9c39c4ba99164c6aea4d951a54912433241f612fa904e48d4025d5bc6c0d87ed9db745dbe564,
    0x242442a266dec314c3f70a283ba4ecd7a8391902f6a8d39f516a0ba3d66bcdf8eb03085e50d8059703e2dd18a] (by decide +kernel),
   curved gateData90.1 gateData90.2 [0x316c5b72d4164eecd4a556dec9515a7c6f0f06fe404c6304367672ecc7923a6317bc6e63e0100d697ac84f91040eab1b17387c5493a510938c7a6be917562c210a98bbca5289a0c573e1a1eac8ee7aa4948b76db93d93150630e,
    0x7a53fe2a7dbbc4faa8ad0bedb460d651d78d32ab11199a5b4b3074b02b4f29a41aaf0308fdab5b315fa03a42606d5824e082b4884bafc9e98c5fc79d7c3d3d096605259b45694a0b58aa284acf1283c3a73abbe1381735176ea10d5e847a6,
    0x57b5237999412e05d44697682f9fc051361d4e116771a81cafb4a069dea7556fbd94384979553d916be52a0d04f2e59090d1a0d4538b60862442585cec88691c618eb11ba0fc15fc5ffb032f6b7c9da504bbee5f526,
    0x30a25a47cbc493674f24ee08cb4745f1cd1b2d399fbd8f277f7b59f856119cf37056fd352c03b3fb1029ad1fab3babf4506c3] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch94:TileBundle
    (Certified 24 28 (cell 1280054420482048))
    (Certified 24 28 (cell 2000102420480000))
    (Certified 24 28 (cell 3000160020480000))
    (Certified 24 28 (cell 3840240020480000)) :=
  ⟨curved gateData90.1 gateData90.2 [0xfeb702b7fa407c601a2f1df4fbc1bf09b1a986fd34bf8933812c7312606b4cf88751c0e1bd1b33fc5c34a60d75e10ceaced99894343029b6b7187f499d52c89e92e4e5fafd14e8ace03bc734,
    0xafba08cdc8330ee4fe4fb966cd055998f042416056529ea9b3616b8364323f12c5e0ca265] (by decide +kernel),
   curved 0x100b7cc5775b6e4edf735c0b7bfb46372722176f8f2cec52e6e0aaa2a7e19eb 0xfeaab97d1d3da02421d2bdd45 [0x2fe8e33baecd20feaf80afe8b9e6698938873d9a0e70f8386c982941196d7aae745523b58095f3a6cb9e0ee9d3efc5afa3a5a325dbe11a4065d0b6dc9e44e254f3323356d5b4ce4f7126ab32521b93c5092f3a95f0d75a6b490a15580ae0a,
    0xc76fd41ea32f99a60a38ea5c86f5fd226dd2030b9d7dcace975479d41cafc16f7adc55ca3825784a933cfa519e05ad84aa9215de874133213c577fd584bd20dfdb1258019e9a9deda5f4cae486bf551f528634f4c29b8ab9e0d69f3f91770] (by decide +kernel),
   curved 0x1174c8a782d44922f35a3a29f6efb1d5bfea36a8baf6e208f284b7f1ed79cf4 0x1131e3a32292408531df2c6979 [0x6bb8f2dad33eb0bc47a8e20bb3d8b7bd80b27af8fdfdef27daf2166bab904dd40fb86066489a5c26649858b5ea173959e7612d13759854df07dce038904cd37d3cd4a518f62592ae35511beefef69991eb00bfaabe23632f2b5032a61c800,
    0x255205dcb9e5c98b1f4454536ecddb397c52befe26c2e7bc88bbbbab9ccc03f69b5e07ef3941c497c13426a299c3bbe77bfa7] (by decide +kernel),
   curved 0x12dea3efd2a0d025b2528507089d9573704339d2ca834541c57c97eb19dcd57 0x127e2b025d0442b16c530ee5bd [0x59528653d33d9b9a5641d9d8377a13fc9c342f55510672d83a1f675cefbf6daecc406a4c1] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch95:TileBundle
    (Certified 29 34 (cell 3125000040000))
    (Certified 29 34 (cell 3125000080008))
    (Certified 29 34 (cell 6250250080000))
    (Certified 29 34 (cell 6250000160016)) :=
  ⟨curved gateData91.1 gateData91.2 [0x1f3c8d0a8c81669e430c1160f31145e2911207592509063cb426dc1fc286304734b0fc84281332f9326de9f4d37de27ff2] (by decide +kernel),
   curved gateData91.1 gateData91.2 [0x23ac228cb6588a72a7e891ab37535cfe5b0aa99af7bd52276e40fe4e26b19250c0ce7e134fcee3f2] (by decide +kernel),
   curved gateData92.1 gateData92.2 [0x22fb967ebee42fe5808213b28c06d7ca5c9d3377c15f9dca64de6723458b04abaf7b4dc335a13dbe] (by decide +kernel),
   curved gateData92.1 gateData92.2 [0x8ac5af84bfcbc956f6d4bfc1e588771e1e50d1b84d4a14b3b9fd00e05c9fd980291937b5084121d4d9bbab232] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch96:TileBundle
    (Certified 29 34 (cell 12500500160000))
    (Certified 29 34 (cell 12500000320032))
    (Certified 29 34 (cell 25001000320000))
    (Certified 29 34 (cell 25000000640064)) :=
  ⟨curved gateData93.1 gateData93.2 [0x8a37eb9d03268b899a24e0cad9e0461d5d8384f6d4bf90f84ea5d9e364a11db06001a20d0966502c04900c49e] (by decide +kernel),
   curved gateData93.1 gateData93.2 [0x8507b0fff79fc4470fe96a6f424e9c8bd583b23244e208e482339b0b97823529e7f22e9ebf57eb07a94e9979f52b645cfe1ed78f0be] (by decide +kernel),
   curved gateData94.1 gateData94.2 [0x85b8a7ab1515c16bcaa9a411d1e4c1287853ac164f5f926bb1e4d7acb311e603f834f3ff95a63a201c9b25955b15be32d48693faaf6] (by decide +kernel),
   curved gateData94.1 gateData94.2 [0xf3dfbeaa28e6cffc4449e20c3e5d099b7a905621ffb5b1db7035b61e39a8fcf1d32d6dc1444c473865054348672e8f45335562b75ea28b3d5e9a5bfdbc4a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch97:TileBundle
    (Certified 29 34 (cell 50002000640000))
    (Certified 29 34 (cell 50000001280128))
    (Certified 29 34 (cell 100004000640000))
    (Certified 29 34 (cell 100004001280128)) :=
  ⟨curved gateData95.1 gateData95.2 [0x84f463b30e46c121a99150f7439500f5abe3ec9c383e7c0ffac6aa5db3110a9a54e3132b78680bdb3458adc93958ef19c4994dff17403ad849f29b2bc94d0b91c4cff5f3aa18fd6] (by decide +kernel),
   curved gateData95.1 gateData95.2 [0x232d5b49c54b9122c29409bcb610cf72ffc41d632ecad3121dfe5adbf21754cf05d09135c35258ddf06b3cb91440942b76c11b9d15cf06ef50780320c5b3fedab25a866,
    0xd8b4de8ff9261d00370d5a5c619a3e2c0a0366cebf78ac1ad29b5007ffd15cb7bb55c3405d98e03dacc2b08ecddcbdef345d2f6dece6d4f9eb5c1794d52cfca755b152c7a6360c0c2ec0a1fbb070b27d63343a1e6f2,
    0x335b3d91ec98e7a25172c5389150458dc45a0336f23ffb2c9317e2fec6dd8d8d3a5d6ede7f06be0c36c8483ebafff609792b246f0a06c13ab4840b92a535e4f26add782] (by decide +kernel),
   curved gateData96.1 gateData96.2 [0xf26e31d5554a04a86bac1e2b3b53d9be5f9d35b37b63dd3c9ffac5aa45453abf8e4d01a759d058cf50bb8e4f3475221006236da229fa0dc9ca6] (by decide +kernel),
   curved gateData96.1 gateData96.2 [0x3994b6ace3f8164543aca0f589eab5c5681b0929b705be3bb688fcf669bb851ca2f99484bb884d0484d730668e51fc1d1ddeb1f09100a8b095440a41ae7beee279d8dd597330fd06,
    0x17ce7a10389a2785639b9559c3b917f210916c9030c834c21aaf3469f9c7b317d8840517d03a8da2e7d2bbe9092ac3ff30259bccf74d55feb773e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch98:TileBundle
    (Certified 29 34 (cell 50000001920256))
    (Certified 29 34 (cell 50000002560384))
    (Certified 29 34 (cell 100004002560256))
    (Certified 29 34 (cell 100000005120512)) :=
  ⟨curved gateData95.1 gateData95.2 [0x23c41df3bed9e11dce874597755c03fcc9b06e22951884ff23bfec6c70821a803be3b696f8c54ceb36fa8f9f4bac5ac514dfaf2fd2507dd3f8bc1c731f2611b0fc719760a8f43164,
    0x95db71a43c62a109ad6c0ba702b16f1aa1165a1934bfdf0737b8f2d42ca75088bda1fc703376bb98aeb8da556948e68fdd19803e4aa620e207df1288e75168d45e67025fb88bce102484e42b9d29a574f0dddfbf85c,
    0x24e2057c65a8229370a103f845910556892ccb85f35043b95f14b27a302882a55d95e86dbbcd7c061da0eda3a2c283097bd7c72872ec66b551f377177b1a63f33d3a006] (by decide +kernel),
   curved gateData95.1 gateData95.2 [0x23146ff4b83544295f99176c4b11ef8d2d0638a704a215de671ed81e3e4f602c84b364a693c0a25dbe0025d1b579d0412484321842b98f061b0e95af66cfde0ab299e17316ba19f42de9ebb62,
    0x6f8da3ba8892162812a32eb39db883763058d9d11f03591e9e253f403e45f4efb380e817b3498c0cf32024cb1589fb70a5407590af76fdec147ad9b18960ceab23edc6330afdbb0d35c13acf152bae47141efc9020c,
    0x1ccd3dba4cbafe5bb71bdabdf4a02002cdae0283e934adf3dffa0a51d8e881c2d0c361974b810e690623f7431f2e74196ffae98b1015b1637659cdd8ffb77ce591528d2] (by decide +kernel),
   curved gateData96.1 gateData96.2 [0x24299c532348a508f30e5300d426477e4af0ac4bcd9c9e8a105e0825e625584b25198f18553f1ed40c6585cd8a69ace5427f98a9dc9eac23d64aef751366ecb164973346bec3446de6222de92,
    0x7935956513097367fb2684f6f8a26ce7189fce0cd6b82dcccf075ddcd0357f5d1ec4068322ece77659ab4a506dcefedec50ab06a95ba02ba3ea2d619620a7518d23693b29909254b17ee5a4d49f8c6a001272b4cd5a,
    0x2130ae8e08803aac55aa7afefbb4dc91159028d160b7d598f54e6a238e197d33af38338d4f6a78f6bad7bd424bd4f98e9984db9631f69b5b5eef479758016ae9ca52b1a] (by decide +kernel),
   curved gateData96.1 gateData96.2 [0x6e723717217e4b4488943ce4ed6f0810d048166068d255cb19d9e41749949c0194ae2ee14206ecbf975ad9ac28d9c010445013b840fa6b59890a9f7b940804d07b365d2e7be636103665c2f8fda492e94,
    0x2eee5b29044ddcb674f509ac57f5fc5f96809bc318cc93230150f23164950dff58bd4804b52dcafc2b26e4fee1465cd07865050f29021859d5025504618dd007ea585b7a18e8709eca64d38152b2fc3aa4a44cfdf12,
    0x6f6005843d655224a0d0e0e0d4d4fd5802790c0319f8388376e452878ea40da3e8f363757918844bc640336fce0d3f21368523ccefe9c65dd6eb3db744e6ce7b60509cf89c4757da35b089562b55173c0a26f53527799f3e1f1c,
    0xe8256352decada70a9814a8389763f6de6cdc62cec3820e867aba620b18735d395d42fcb0fb24cd193ffa21d673868579dcdefbf65ce6003f3820ef6d4e4837483bb4838657708dd16a58d5a8c55640115e915f9a849cabc1330b9c80dd26,
    0x353c734da218b51a0d84fe4055a26e94fa1ca3b4a21e25c92f877fd63c70abc371804c6b1735aa555a11b2f624d011c3d68f651ee3cf004b53b5b05552d720e32e4d37cb3c1492fccd8c412c6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch99:TileBundle
    (Certified 29 34 (cell 100000010241024))
    (Certified 29 34 (cell 100000020482048))
    (Certified 29 34 (cell 155008001280000))
    (Certified 29 34 (cell 155008002560256)) :=
  ⟨curved gateData96.1 gateData96.2 [0x25a6481a6c7ede96aae65e2daef5f01700a14ef8b78e786e6a63c944233eb6d1c2e816ba79d489a87095c8ae8a818703e222fb24bda6d5053ce1ac08e4a83e5b6bdf1fae90c86455019d8c6565efc390,
    0x262965cf30f882a2fae1dc42929368fdfbef779914dcd1b31cf2eae0a226a030d7765a45f7d30794ba308ed65de132c6415c1f80612317fb7c11c01c7effccc3162a2a544188f790532ff1efd73c92f0e09f9bd751c,
    0x644b81b344109975bcc23e51f9778765712b01a53974f3883a9885717abfa57ebd4b9777228ed97085eeebc83d57c56a1e1a89994ce28f6a71a6] (by decide +kernel),
   curved gateData96.1 gateData96.2 [0xb8d983c6eb426c8d5da2dbc47c66508b246575bb40547454843f977660ea87e388c769ac699694fdd0a5cecef6f989b600789d764417a2d6ced4590afbfa] (by decide +kernel),
   curved gateData97.1 gateData97.2 [0x487569941f01fbc02ceace457b5fe293f75d4acbec94b67f2d64e68aea0b8a7bccda95006dbca0ee93075dbcfd34813033263327ceaff531474272d,
    0x1b7f4cfa5364e45512f818f9864fcc9b79102719d2f2a0491f0428281fdbe46400571258933bf83172d49f6a44947e2fa46209b752ba01774a202] (by decide +kernel),
   curved gateData97.1 gateData97.2 [0x2543d46f8d2db62301411c192028fdf82465446d5436be3f5aa2b69e213a1f5a83098321a441887f3cdf7a66900d2a18570bd2d89252c9814c782d1287e25b1262c6592b455000a0e7b950784,
    0x936ccebcd48bec29bb3b408f74329a0d8a10c97b1b5a97ebf1ab41896dc76857caa75e37ab3f277ce042b0a92deb97043a6a11be4df9f06036aec8015a56dd2de2687b0e5708fdabce4b8334d9d9b781c7e2c6d5b12] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch100:TileBundle
    (Certified 29 34 (cell 210012402560000))
    (Certified 29 34 (cell 210008005120512))
    (Certified 29 34 (cell 320016805120000))
    (Certified 29 34 (cell 320008010241024)) :=
  ⟨curved gateData98.1 gateData98.2 [0x26745be9bfe91e64096161eac7aaa59bd9dc31ef7a6c82078e470f26e3d8fec2846a114e33167a7b80760dd5f13142c2383db4f6b26b81fa9d3d3515a1f6fb484cf48044ffc9799f641a40b4e,
    0xb812523773d66a443c475766170a9492ec4f4aba77e32f310d2ec871b5ee24749c76678ea6aa15eab56d6051dc9eb4fe4cc026c6f08e14ab8099aac26b78c198c8c3f54c4195ff856f,
    0x10e88c6fca55956bb63ff0c5401302d36b6a4c23a6e8d535ca87a104021027d38b459422ab346e39cbcd9cfbdedd37acf76567ac0b1e] (by decide +kernel),
   curved gateData98.1 gateData98.2 [0x926a59503c2e419555446bbc2992defa9b2709bb274e9aa5a79027a08444dd0302a4a54b10ffde84ee8540a386c7e2e389e0602eef8613c0b472728effede190d9fdf4174229172f571ff40cc5a504848,
    0x37f11983b6fe09963295777cd4e226f87b974022bea0f30885d34a332f495bf255af8e0dcb0bd3602713cebf00bc3f9b32389ddce9c749b0273c59c3802963b3f70c5f1a767d8e23595dcad8295f582626f8f450ce8,
    0x4e29f5455f4748cf4cd99d3df4ffe42664fc353cc834ce423b2f0a9df452d2ba495ee988fd503af3a0b1a6e4064f39a95f1bae15bafc2fa99d4619a5210176705c6e15d476dee87f56cb7fc0ae38a4ed02] (by decide +kernel),
   curved gateData99.1 gateData99.2 [0x18f2075cd7e48a0da6a1921d9e70ffd76ba16a16b59090f674a362be1f20a7910d7c2ca2b7b1acff56a9ad329162f36e3165e7e36e157e4d8898cae477dddefc1d6d95eac0d893ff769bee31aa0c040305be7cd3468,
    0xd35b1bb925c8109698b81f97f91529d1ed102228e0471055080c17b579759fd9912193084eddfab7271b93fc5d1fe094f65ca20c13193e9542e1a799928a12e8a34b92db4d2e232b395c1459253a3725bb79,
    0x107829add8788ab29e034ed41ffaa5a60882d173221b178fc6b62362aa5bb87d9998387eb4085b365872bf8390f030f9be44200aaa92c2907c4e913d07b84e6df3c30d6e480864cec64bc311188f,
    0xa3a292f84225cc5b13f15a6dd5a76c6b0b03f76acb8cd6e5be88fb01bf47c6058de22ef5cf20f49a16ebbd032418d3c35a] (by decide +kernel),
   curved gateData99.1 gateData99.2 [0x97fb0bccfbc38721571a3089a6200963b3c8ab9bcf45c20c29df5a0ee4f5489dcd14776b3c81090baf43b2f0cd83e54efc0138ebcee3343750c29c8cd342fff3401ca97614ac0a1c10f6a883ae00180ca8afff40fe21dce8df2,
    0x720f3aae598a1a58957ba71a8536a3898f3a6a45500491ba8d82a1244590cb8262adb2698834dce7f286fed50fdc2169e22355d73ed60ff757c6c0825b253f79c9c540c5669768f4b1fc45f6e333323069700edb10e23a4396cb4493a4906,
    0x1bd7c5ff4708abc07ca09b39bf9cf9926aae861789901e7cc195c122f84a7a98432841a4985e2be26a73d30c4a0f131ed8e90cd46369eac059d93ec09930dccece23189b73b2523a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch101:TileBundle
    (Certified 29 34 (cell 320008020482048))
    (Certified 29 34 (cell 680025605120000))
    (Certified 29 34 (cell 680025610241024))
    (Certified 29 34 (cell 680025620482048)) :=
  ⟨curved gateData99.1 gateData99.2 [0x33306a3c43d9038e767463acbbc9607253f89365ecdf3e7ea0cf9485e5ea04733abd4cf55707d017fc303fc0a9c622ab9214d76ee7848c8857d86434875f963a070cffc58010a97ab6fe1e014ed4f1f96,
    0x356f5aef56ca05925162c0ffdf196559c129fb72f6ebb0a5fb6491a6cecccd1fae6e8901f83351c928e72eab6] (by decide +kernel),
   curved gateData100.1 gateData100.2 [0x2ebbc4fb839f4fc1323f7040c8eb31ca6f24feae4ce266794cceb128aa566df1533ae8a5862dc2118ea209e198ea977a991665bc11ed4e263b0a052e682175632c6235c322be1fb5e22ffe29aa695d01b31170af61d7eebfe078,
    0x914cf21391f41d5ed69520de89c29463a4095a92f5325cda7a307de056932cff5bf039dd5eebcba1a4ccf0a6ba96ce1bcd683de207691a21e0ad3de64837d313376dc458edbe97c04f2515ef877c8ccfa8c983ac8c949477bb257a1ec83b8ba34c6b2a,
    0x8db03b800ab16eeba8ab1f6ced8582b0e1730263374f2c31b5d00de6dac25ed2652e6e11e0dcb71d946dd3280890fffa87f0f7ed9e5f52a96e8833f642a0e94f3b4bb44892a7be4d35d4f71baff74520db20618ff0fb161fff818d9fcf18c,
    0x7f64626785d95bc5d63a50c88935e65ada76dbe88a4f536fcc1dc2ee24f411ffc0fb61e82b804458a6136b4c33f56777e686a187e07a42a588e19632487a338ef5161310c847b71991a4fea190f2e3659e59ccd6e7d5887bc634,
    0xd9e151b143293fe5f3284cd89f3ea3b39d5987e691da1ec929fe86f21ed90151c12ecc4c4918b92ef875619641c41d83be68a72af853c3df73eda29d9141037ede31f99af2938347e7,
    0x6e0b8e4fd46c8a4b1801d93e5843e2ad4356821a6b6ed8524b2fb7a6d5035877d8251c6cac3b5542] (by decide +kernel),
   curved gateData100.1 gateData100.2 [0x19fd05f1b6cdc61eaa05363f9b0210367f13e9b43b9f9fda79333ae433cb57e1536da7fc305843316e75b45a8f8347475de92aed82e36101770066acf4080c0abc0d3c3d3098b50c9febf72c71586b41fd649c7105f7eece490079a16e7d0,
    0xcefe2b30afceff73b98dedd3c391c4f41b3dfa6d2b8ab079e1cf4c0acc7ad30cb89f7ccbe195c602450383f06a62e0d55fca3e0e152c970476ae136b8df4efa9ba637e055af1334bae1d955ea2a18bbfa49a107753176ef79525c2c84fe31030860cf3af35468859dace8846,
    0x14d4ef60b52aa95d5d06aa0faa060c84a2202a13514c8b28c9ce258c11cfe627628773ecd03987d8b159f75eec9eb28c8e8f9fc6c7663786ce167e9696196555fe126b3188946cae544040aaa09da4708d82656b6c16f456e321998c266a89db7b1e022ecfb1a858e3c331778,
    0x5922e84a7492a63e288680cec9efaed2961737028f0d42865906a8db741a034d7ba4955d8401ca5eb467a7949c4e59f38c82e341d627bd486130f8d34c8b1f3699cbac911d5ba2fcf9ae9a72120e37b537fb80667659bc9e8676,
    0x1288812bd80f59228007e4a37940ba0fb4272a5757781365ae0efcecb9ae5b3c16c7951814115b1554b51e8710f26d6f13127238fdabb27395fdf99e7d03ca] (by decide +kernel),
   curved gateData100.1 gateData100.2 [0x8225785590ff307b0f3d23c6eee55a458a2daa23ac6136970d01eb6addda2f0bb278dd23537e7f6f01b63df856b30826bccf25678a371591e297169abdae31f9519778a52b0cfedb427d00cad175461568fd4be8b2,
    0x44913f58e9e96dce3a760c0f4ec2cd90546ebc592acdfdbdd349f53e067d8ac0ba42726dfd487e45142b00edb6ce1997c1df24448fe] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch102:TileBundle
    (Certified 29 34 (cell 1280054410240000))
    (Certified 29 34 (cell 1280054420482048))
    (Certified 29 34 (cell 2000102420480000))
    (Certified 29 34 (cell 3000160020480000)) :=
  ⟨curved gateData101.1 gateData101.2 [0x69f414c617a8462a6210b61b19ef6e8be2984562109c7252039a765be04846ba1da20326494995393cdf6b4794f57a420fe9a8dab257e2c037d841560ad7a2a0f9261013adf6e29ffe494b5b39de0c52ba31887813d9a4e182ab424ee1ede7330e3bfb673b23a1f438278096,
    0xc1c3a4a7442b47f117050d2ec6e541a5fa588b7f911e0c6e2cbf7fa0af571d2010c67de9559d9b0214a94171f3589d019fb69c92b56c8ede1a64160315f1635200d6abacd0bb709183371e6c1e797b9a28f7e2e561f8154de3dc165a71dafe5e4ff5efb976125ebf0075eb1a,
    0x6ac577a5eed376a22ff20815d0ea23d07742cb4f0eee9fb8ae27be87638bc55e8bf8a424811659d09303cbd9503b072b6ce0587f3225a8a3aec9fe58f97a9506623da28e1de412e28d5b1023c29f46a783f80bbdb1189faae2937d932edbe,
    0x36136e013146c0c889e5b3d2a5d9695041e034892066df336fdbaaa53bb98bbfefe87643879351467f21b03fc355baeb91c4661afec8eef061bd377572f8cf51d653d6116b701b3657c0d0d3dcd0329ccf688eb0120bd136ed52a85720ec7911,
    0x3c2c6a39f281a9fc6d2e79812df8c07785747e794a6a8b31ff20c1659181b99fe43990ccc7421f2d9b92d1a5a47a6e9a2324bbf2191ebf] (by decide +kernel),
   curved gateData101.1 gateData101.2 [0xc572f174a287ddb6b8b68b705e5658dd046dd98683929800ac9cfdf258ddb500901604f1c992c3b685f5df69e81cd58dafbac2d6b6afcd1c244691d9592351ced96e991b24d056ecc42206db07ee65c2c36bad0ca2,
    0x10b7571eb0f1bd15e511a8c0601eee638c08a4c1889aa7e45e151784b1ace13fccaace87e715e6db14b93e05f1b7] (by decide +kernel),
   curved 0x38ffd8e94da2a752bd0a21363144b84fb88c993415c535b4e3d0837794876d76cc226d052c3 0xffc17710253d4273a110e8a70 [0xf01bc2f358108b6ff99e2a586ca904fd480eeb5a467306205b016fe1cbef9fcde638d106e60b661bd53b322e2508fcc8054162998d07339a09a8d7df73318127260e75e63cb835cdcd5129160a930fbffa74e5868abf131784543c20f478d6d7caf68fadd8ed8dcd78e8214,
    0x18c8103d183a655d0b5313d3f172b0bd21b0ffadf25679be61a7a61b37879d8ea007f9f8b8218e8bfd0fcab312f365af804b194513caad65811baaac705ce3c2594897b554913b668cf5d2f2c61a2e77901f2bd97c247d1267265d94c912554dae03ca2c38cea1b80ead58e5a,
    0x3c00b8a149babb5b555273edc783f0677ebcbd8414271c47623566e3ecbe37080048521e57a5bebaef6496f0abd51440063f59fb8fb815db1874475a4e9787bb7c113aab9cc8820e186570b57263e5ed2266555392a] (by decide +kernel),
   curved 0x3e02dd482b0cea8c819c2fbd46418bcb53eab6836a71fcf249d7bdc7bbf2d29953a6770efbe 0x114c18743dde7d1f8bdbf0c814 [0xd12a0f981cc5c23f386e201825dbb20a1e1fffc686bb648a0e6c6a9eeac70741b80a35fbe32fc1590ebbfb5b93d800d8ca8d9c6d3c3bd966aded953037d99d35a270108e1f11fd3f2b768ee0bc19b2529e946995fde442cc2852004102aee0b,
    0x1125eaba6a23f83086bd3289715d65035616af79afd1417312df06878a3868014a1b6e9fd2eddb3f5e2ea7bdd97f91deaf07d] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch103:TileBundle
    (Certified 29 34 (cell 3840240020480000))
    (Certified 35 41 (cell 6250000080000))
    (Certified 35 41 (cell 6250000160016))
    (Certified 35 41 (cell 12500500160000)) :=
  ⟨curved 0x4307d82672d0eec9f59195cb0839066ba4bb501071a4cd6415aba1a86f1c8f4b84d3a88094b 0x12a229d87673c573b6bcc15eee [0x569ec99765e7c6a374e4fabc76cd81c8b7fa17b88303efc976e8c2b42d8db466b363cea9e795d88b63] (by decide +kernel),
   curved gateData102.1 gateData102.2 [0xdea8436068d7418c32ed3166b566d0e21701bf764ab22ddf556a4571e51dc2168ee55d0a1151046f9b6843030a7cd59afb3daf397c0b26fccf6dc7cfe958ba1cf0b3b31e91ae392345e8a36adf7a25ebea6ec3084c5d01de214a] (by decide +kernel),
   curved gateData102.1 gateData102.2 [0xb91411707465d9f116c59233627904a7ed3e6be2177f29c4d181f94329d25b8bbe1e56e41ee3b6805daab005ad292e6886] (by decide +kernel),
   curved gateData103.1 gateData103.2 [0xbac741035cd98c0d4a1133c12fb213d7cdf6a9c08351eb06676e6dadc1a113dee400ee8c3c574891fe23d8dfc26d9489de] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch104:TileBundle
    (Certified 35 41 (cell 12500000320032))
    (Certified 35 41 (cell 25001000320000))
    (Certified 35 41 (cell 25000000640064))
    (Certified 35 41 (cell 50002000640000)) :=
  ⟨curved gateData103.1 gateData103.2 [0x5a7c4ff49d3773fd610bde9b9e13e00a5a2d3f636959b0fe7844e30779121ce16b4764cb1ad9acb648cd2f03bc54b1bac271d1d0e92] (by decide +kernel),
   curved gateData104.1 gateData104.2 [0x9ab41b98f28702a1580b73e3256bd09fd397b3b4a1056171ba97cccb54e655533d446ddb4574fd3beb681c1cbeb744cc82fb80cd39ead87bce82] (by decide +kernel),
   curved gateData104.1 gateData104.2 [0x3af2f4019089edab34d22a2d9744200d8b54c6aaa604667a4b27ec836d519ac17329926131ba792cc433bf56d2bf625eef4da91c965d9dd72a0990b25e37c016e8a8541f550566] (by decide +kernel),
   curved gateData105.1 gateData105.2 [0x47b9bc875d22b005a94e874910c3ac44da65fde5c044ce0c7e7d648648efac935ef93cc1b7503702e68a47eb8a9aa063d415021651b7e9a803be44bd9dd24c06a986f320d01d14c27d7af526cae2c2c82] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch105:TileBundle
    (Certified 35 41 (cell 50000001280128))
    (Certified 35 41 (cell 100004000640000))
    (Certified 35 41 (cell 100004001280128))
    (Certified 35 41 (cell 50000001920256)) :=
  ⟨curved gateData105.1 gateData105.2 [0x41fdbbb572cfc623f50999d1fd3a6b76750bb72f656fb821a3012e3e515c0c1f7b5f05df58398aee80df2e0a59aeeecbc5371763bbb0b88802a0c10e66c1c729cc6d70e5906de2d66a4293530,
    0x18d20db978584c7fef22abb25cb994e891a2a0f8794c3bb27641d9ac8b667ddef24a31c664200824ffa6c910d0677716d767a34271496187e98d61059ed39ceb071dbc5bc424cc2e93793bf78f37a4b57c66036f2c5697ebb05065b5e9c830,
    0x6257b11cede8933827e6a5119a350035941b7997f9a778332e97815cb3e259a98785a3e4e337354ce3af2a9f20166c7db6941ffc42ba5a0a5512be169dc6a942e68f548c57e164ef2953ed06e] (by decide +kernel),
   curved gateData106.1 gateData106.2 [0x44862fa3b4fa6fa280cd631ffdc106311040be9b1bca23b3a5bd6832dea1f6e1212702c3e49b982d36e32c7819c1062de6688a52e8aeef72ff460f30114202b3f7139be] (by decide +kernel),
   curved gateData106.1 gateData106.2 [0x92b2aad9bb124b96b78c15d1c42f8a35800b39fb65181b019f795d0a0f7bc7198fdbe6ecc6e7cb6addd813f7adbf98dc1bfef2bf4f736d2c8abdb108e775dd9b991bf3323,
    0x1dbe62ee1e104f521c1a1af7a7f997779079d2d84f83c06b67c7878a609c4acc3bcc8f91af2076e9b121f0b2d9511853d6a84a022fdbb29f3d69068c11eeb6] (by decide +kernel),
   curved gateData105.1 gateData105.2 [0x3f7567d07f1a80c421de85fe6ac8ffbadc5d7e68d116f4a8530d105f371300d9e218aa60f552bb334ccc6d38a0ee901d8a26c70a36bb04336063aec7f842fcbf7d8cb01efe8e628b9ebfb21211073ff41a,
    0x17f8ee5044b5b2cf9cd645b5a507a43fb6eaf518b195a0f1556a3147e7f7501d91153de3ed90444604faea12693afd9dc70466583dfa6ba5bfcb21726478e4cd77ed4f7c3b77204f34f7dd3bc967a478f5dfb8da7ca5123822b5d9d4e41f7029f129bfe,
    0x691689aa8d6d41b1f88cfb9edbb86e7f4c601aeae77e555f55c16b17888cac0f91e4df1962cbe5fe2109351cd5535dc6830d26bd21955a28b98a778b525922a784181bdd20ce0ef25f0f709089bde96716] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch106:TileBundle
    (Certified 35 41 (cell 50000002560384))
    (Certified 35 41 (cell 100004002560256))
    (Certified 35 41 (cell 100000005120512))
    (Certified 35 41 (cell 100000010241024)) :=
  ⟨curved gateData105.1 gateData105.2 [0x4725e0d771f5c0f3b44cc4e0e0bc75a807286d3a8ba9eac6e77eb96084cf46db08097277e23c8068886261aa1cca703a5270e6894a7c689205194391a77bcd1a612629a314c2e1a9d36abe625faa5e6754e48110424,
    0x111288641ab65399cf905b5454b59ae7d8204a8ee891c423277a3a30f4e1585466290c631e141b0d54e17245b600f2cb9a000ebacfb5392e44eb8a076ee28a6a4e65e44e9a02eab7fac1efb0dffb80d82aee481c6b5af6394c7a59c8351e77699634bf2,
    0x50b67f2b6afac3f4aa70e2817725faded2ea2a1e59d2965123920329a12834a94515b557085336bb065158bf45a483372c4ced03b0bdf444f61ede8f70433f15af5639e37d6984b62a0d3def34bdff416a] (by decide +kernel),
   curved gateData106.1 gateData106.2 [0x4931ddf10cf00b97f6831cd03e422e826fce1f75cbff2676afcb39a22865f6616213863c21183e1b3460afc0ec140a79c6d229ea83290a096206d7e1ddc9a760a5c5628ecce9d7014a43d99a5ff8125f187b51fe206,
    0x13bdb299a87af2010ed2c692432b0bf070496f5cbd1209b4a136ed4e1480100bf22bdf8cb55cbe3f0aa068d2f6b161dd7a96de00eb662e78d4c3ccc6faf81b0ea42e0d24bac2bbf910311f11cad4d0917055301d61614a72b5d5d3b25c7d4cfdef7d782,
    0x3d3413143b73fc1016d9b0625661198f0a7a920088499a6ccbe3623cfc0090df0377bed4d3c4e535c88799c15afd6989d4ff40d5eff9461c61983d2dd107cd03069f7f117291e47c6296c00e6] (by decide +kernel),
   curved gateData106.1 gateData106.2 [0xc6fb4bcf6e633407309719227f2ee7a74a334bce0a6f7ec8e49158015d271fbbbddb27484701f8b11d7c575a9c3ff73bf76a55baa93990e686ac7721a7bccdbb6413d2c5fb9ab98a9f439243bd394deef8a5c680c11e189f86e,
    0x4506007ff09cebe35f96518a6f4b86c4e93f7d8838769b8cb45c09e2b631c80c3f6b7496b778c9e53b70862ed3b5153b2becf5e0af7c6995778d408d303935b9e50eb5b79294eba6ea13a1ffb1beec75c163dedf44462746610eacc91e81a,
    0xb28e0628f08e5d33078ad004da1a09def58d8890c573f60756c4898fa64e9b85bade232aac81a2318248512379457baffa111f4b0d04729a170cf488d72511341f8dc87e1c7464bd9a6679a306b4a6dcdbd2614a440412866f17219c29fe783d4c4bf2,
    0x157c8659bfddb51d9cedfca7f84e1eec7ea87d806b9e8c43a4401e04c248b086fbafb60fb26c60c44e7f72f9d6b2b15b2567880f11888cf703083708292d49aade1c35e17450a23be15866ea8c0be84a7f7cdad11e5e605fb1b434f02407e78f8debc01e2b39e900,
    0x794a652d2da8adb82472a3fddaac09fc5778eae7e38aac189534d0ec65846e06b3847905a6fc3bf013313b5fe3ef14fbfb03a0f08e41b93dfdabf6cd33a821e5dcb5da25f9cf8bb6ecde08eb0e29135753f87f50a91bd762801772b844c904a202bc7b86d98cdfb6c98b1b5eb741489d23c26f79f597339f84d4,
    0x430fd152367b69b20427f0e966479ecfb810fcefdceea0fb5c13935853d852129aa85b6cd41d558ba469a82dd2cd33858c122f23c83acd238f4965aefd08399b7e14d5013156a35d788a2a2d6ed66e0236] (by decide +kernel),
   curved gateData106.1 gateData106.2 [0x27255bcd3ce3bc643cd4d29c61cffad7fc2fead8122b55422d3c0fa33208fc4868883917176af89531ebe46b20e83f340ce855211f1da6befa8d5bfcda428d09020e5342a65f6db1b09af2211dc82c4673bb1263637324717b301a18769e4c,
    0x30b76c6c0fb85d449baf6df7e5e346eec5927173597d76aaab4adab9578a4f13d2fb3fc25ff543405897d15060774a1969c9c486df9a3985dbee81477a973e76f8e5456b579b0f83f864f3ea39712f5f492043ecf6b62087c35aff35dd384,
    0x8d3d1cd0beed3cf966d76a9522b4d235ef5e43246952cabe29a969e9f4f37227d9a50b669c4e0ec3aaf400c08ebd4841e6837d932dea8e14d5982e5e739790f15d411a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch107:TileBundle
    (Certified 35 41 (cell 100000020482048))
    (Certified 35 41 (cell 155008001280000))
    (Certified 35 41 (cell 155008002560256))
    (Certified 35 41 (cell 210012402560000)) :=
  ⟨curved gateData106.1 gateData106.2 [0x5caa6c26712edfaa36e7223e4dee55fa9e972848b7755abcc3c36769683dbc6120fb4df12b123bfe5cff7c996d1e4b9d448f8ca80d83f60f59b68c5c721ecd02206fcb53ea1a01ce] (by decide +kernel),
   curved gateData107.1 gateData107.2 [0x95dd0d112f566943cda218992a2f9de7cdde8277aec91a33b209386a4ef678108272f57125c5d0b5b82ff8675424c5d84741b5edc19763593db2a25ba28a1a6b46abad14d,
    0x2350a589288f48dea586a6c4a9a009939092ed4968c903ba54b1ccd1e7219f179f6403f0aa2035530958ef4fc4e6ead68502bd34618f71d3dfbe54b7054f1e] (by decide +kernel),
   curved gateData107.1 gateData107.2 [0x4b45b349cc9ed545728402aeadc735fdb34e6c0c1d76fcdc31d59739933dff08afa599a328493e72831f8db4c8ece7644c5e327c3659cf9915e192e76aca2276b156d296d413dd0e10f85ceccc0728926568d2f8692,
    0x1c6c3cd2c98c7f80ffb4894d6c68b573098606bd7b1b28c247ecae2fa627af214ad1702c289e1fc663ae093ebf93fb6d1c3b6f0f04ff4dc06e555a826e4dd188fa93fab084e125f3f4d59e509678ae9135c096fbb4430b,
    0x159e965abb6fb26df4dc97c0bb3e1390a121dc8a68faedee62a63ad83fc0d1a5f00111f801f2a31fc9df2df69148ba12e36681259f36491bea84c80774ce5e] (by decide +kernel),
   curved gateData108.1 gateData108.2 [0x4d813a0981ffe6fa9aae7869ac5549e7c82911cd6c20ca5555be5ab956cada954a9947d8aca7c176678689182662284e1446105b3a2a90445618f88b25bf28941cdf4ad8882e6e02688e46d0d75ec3662fc92b40cc2,
    0x15ad89c9f8863f87cd43b2d9a42c494019fd58f1d55a8251b6578f7564d990f9781043b26584f20cc2483ef344a706c31a6dbf7f9d526f1f46df8262a9a5289ed77e0fef20432d0793b435fe1207c92f0a223,
    0x14a983adeed0e8541e4e34a355ba56b6f25761491aadec078a5686cca57d845d418b96c7e6d6d9c96fa694372952e8873e39f7080649a8b9475fa] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch108:TileBundle
    (Certified 35 41 (cell 210008005120512))
    (Certified 35 41 (cell 320016805120000))
    (Certified 35 41 (cell 320008010241024))
    (Certified 35 41 (cell 320008020482048)) :=
  ⟨curved gateData108.1 gateData108.2 [0x26524f28b035e5443f80597ef23c27f38a3876d37a93f55c270b6443aeabea9d033c0cc0d9cd87c8fd78f088597fd1228fdf3c8e3d9bc0028f26dc329c827e3facbe879739ea9c4068fc9f1035233ec5cead56b35d3a7640e70683f9b7f1c1d9340f14,
    0xbd564c80b5c28ac1f9bbc451bc87d2bd5d2b2d65d8c216d5ab1475efc51c150b64f348a83c85f62babfa7c8073a4220d481d75e0c9db695c9fa7e3c58434fbab1b38e917fba9d4d891fc14b2bc8c4ed513f5509e97c26d3b78f4987f1cae24fddde3aa123817d98,
    0x16c0bf4f0f43992f67f7cc3a3c1134b27e34c0c381cebe45223f77f960ea65ed643c3dac9ae85c92685042cb7f4899258bfdd3354062eec54aaa2b5b41cbe4416be1c31c1a84b0ed5126f563fd304fa8a3414b1b2e7a55f3de32559fcd09e7cd34bbb1f0cde84a10,
    0x1007845af615c204002f11d5c4d2e024af4ddc7e692f1949fad93432a5c674eed78c2b84f02ec2e2f72faa0b77c2aac8497abc97eaad55d5db20c0f66a4166] (by decide +kernel),
   curved gateData109.1 gateData109.2 [0x1fe8c73994f788475bbbb91ea438aa3967c78bf7f493ae0e0f9541aad5796348e2c702cdb21ee48706f72610c4be692e2b1046f17ec219d639a16b15a0345d2ef940088692ea3a3d5ff9800451d9f0dae6444aaa6ec617aa366ad1b419f98,
    0x125fec5e838919e3c2b5a402899db58af31286bf66175ead2567b74a7ca1ce83cb39d20bb9b07fc02815df0fe4c4067e9b5da499474be5495d660a906ad8325f4ffe53dc4dfc689ed9905d230b3dcc403646e2e05f4dc1d23739a69,
    0x2289b042e21b7e707d78e47af4123b7e38a17ac3f9db9479c86feb72811006d3c1d8941d1a80c300749051502cbe09a01f944cdb831d2b8daf5128ec3b738a9edf196723d5cef9aa3d9085c460deb944fde0cce74f6d8d1bcdbaed3,
    0x222994dded1b46c65b22eb2e9cd4c27c080cd6213761280ffe1e7a2f3df140027307545f0a631ef3f5ebb6242f652bc5fbdc6c828f3e075eae4ca6ad3ea3e036b9f639a] (by decide +kernel),
   curved gateData109.1 gateData109.2 [0x26c39584c64270d71fa2dea8f5c2132e3974d4aea57b32cb51a2a2c16b44b54c466642147f376fa624c01c97c0e95b66028ea3b5c05386c8d8cd2c9780e6005b45a2d0332063802d1d5c5a10d3eaa2f69951310e0f18a803605b5532f4d824,
    0x310381f97d1dc8dfb935606016c5cf983b1f8f6df1e6e64120827ca9a4f5f0bf5fae4341a53d43049a1f94c0fa538388f87b07df9e9edf11c2151f5322d266362cee16bd4a7ee7be329e0ae4244ef2929fe9c901f95e15c81bc9cd23e5542,
    0x7bd6c3517006e0ef8cdeb9d98425a33eec4300fc7256f635ebfc0650eb82867088b3daa7db068552d02e7cf4f66704c668231eb57ca7e88f1c10379229abe13378f97667e4b0ea4f70cc9c7cf4a69932daeb7b119d76697cf2c0fe8702e2e,
    0x92798f9e071a85efe12aefca59fd3e84c24f4e7899c0d2f0b67643b2c11fbebd90a35376b596b0c6d62d8ee99b656b1c907eb024933f34e9e962] (by decide +kernel),
   curved gateData109.1 gateData109.2 [0x11d8883e6c0431d9320f559c61d88be21e5d7f6c9eacc2d2484f46a2bb28dc5cb45bdf77d660684aa1f2c1824e7c78f3a3767fe21fe8a6ded0ae1f41be93c2c0a2dea5b299a0c6920eeb1fdd02de7228da5a1d232472,
    0x30d595dd69bafedd557149b52cf909a84d334540299858b4cd14bf7914c44947c7b49f6fe65f3cc128f24b4021726a017a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch109:TileBundle
    (Certified 35 41 (cell 680025605120000))
    (Certified 35 41 (cell 680025610241024))
    (Certified 35 41 (cell 680025620482048))
    (Certified 35 41 (cell 1280054410240000)) :=
  ⟨curved gateData110.1 gateData110.2 [0x8f7ea10c4bb97ca31a9cdd605b90604628fe65e7999316ac755cb80eabb2fa9a9d605f6c08ad2748542ce97e8303e1338ddb6096f6c08fbfc703882e754cb8f77adeb1bc3c0e3a8373265645a9ce5dcf9a630a436e9ba725b98104b3e5d19d89f544898a5744565bd1e094b0,
    0x18d27af94a92a6205c19acb7457b196e04c4283ec08ece00427763c1e39468291c676c8bf7ae2c4e54222ea8ca5745db153a3e5b23c4bda7e649d369d86a9500ae533428cf4c24c12da5cbf8a2962437db6337ab77b26208863ff120735a53f6796b8fd66f68e7131c9111b18facd1669f4b1a6556e,
    0x344cd3d1b90b689fa60b69860f7682b1e9c6d8ffa5bca89d6fc8fafb2ce3c520ba84e8baa27d570fe3f4e69b42235ed3f79de02abace9cfe300a8f79f1783fa0040c382c9c4827a01fff0b4fc83528479e867ddc3bc5b88b25be1e094f65148dc4b9c813392ddc5a62c189390830da53844225968986d1e2ee6a,
    0x23f292881ad1722e0edc1aa6aef9245a1df91736699c0e6da6f12a2960cd23067c65ae2a9548422a50fc6023f0269d0d2cb00c80918084e5c64d622c46e360bd05c6a12dd2f0e8f62d378871eb60af24d73d3604282df11a7ed3fce59dc9330bc0ae497d11993d721e74c22ad746593d26,
    0x1a722abccc7f34313a6a553aadc8dbb9c00631996770f5aba67a710efdda6822a5da59d9451bf45504c212067ef5fbadff7eebd869b7bdec491ca95f3f475fc82960facac9ea44ba32ec554401527c920d14c7a9d580681f1ca3d6d9cb97b88f31ec27f21d790fbc,
    0x1b4eb240a356440c63213b3924303649c5830ad2cc2c3c6bd62706f49fa147cdb6c3feef39641cc9ea143b96d66a87cc9c5e0bd425c104258b8acbb2bc002a] (by decide +kernel),
   curved gateData110.1 gateData110.2 [0xb6275fc9530037252ffecc4e3bb84ab3bda85a14333f3f2ec78bc7da7ee9c5c58b6cea0bed9f56eba09a2423c01ff9f81148807ddd944733075a85dc1bde69ccf24b06fbcb1b54b036bf6a6100c4a3164a199bee4c9cf077327a35daf53ca7f64381e7ba0be500737d78be4d30dcd4093c,
    0x9b620525634076f3f2a51c2cff52fe1c94b726e19b00dce75d8500247ec366d34b3f1fd94e4e977d9cc0556d95ce5a11c8043eb56308ebf368ccc540bdd0f5d5db1c17ee53261f3aa73b8f1e23621121d026a94276aba68e5326c32c56810a34e223360cdde0b71073d22fb989050c566656d6fa233e9fdf00a,
    0x17a0892db02d4e38079e5df7f945879f047343a51dade2ef92461a5dc539d4682894b0e1dc067e0466c63864e98cdb54c8b933fd1383adbb00a3e970944c192bf7c8af5a8113717d49badbe371b2249d6bb48e084d51aa3287c095d4713de4604e477f4bfb42648995842479e632d434703885296451086770ee,
    0x2c0a8f85749277a1a6c14baae6ae30e466658178ab7b1f66245b91d6e9ea093f18acca4d816c7e7a6f8189ef90b44c5493592211ada5389ef112f87ce0225fd84b35d1dd9e1e14e31f47866fc1337ae2be4242dd94dacb3f00c5f06879ba8e21d8c41c3db661eacb13138f36c3a174813ba3774e04fc15c2e70c,
    0xaa05382b47c5657c8e02babb6bf06c7aef852ee468f1569e4ad5449b3dec25cf6a1ead48d714b5236979a04e3d5f8c980a04e82d7e688f98ff5dcc6b8b4c0c8ee616c4826d20f27aa1df82642d912f27d104c33baf25354539bcbb3f3d754ecfbbb212,
    0xbcd4933f24d659443690dad9ea20903ea473dac2ad88da6a3d3fd185515faf776a2c102b15cbee6f07abd9e6f6d51e8d072701d5a5cabd301526] (by decide +kernel),
   curved gateData110.1 gateData110.2 [0x28877a1876baade9083fd2767b2d235b92f0c654e32d4cebb9769ed7e9a896ec3733d4777c93879c8878936418802166bed458d7431762eb8f4389dd1275dc2c5aa4d75784aea3b3a9ada0849ce27675ea8c4a1a16016d4b6974634f563252,
    0x42bfa65964f9418fa39a200275ed3e12e2d09698f77b3ed4d65b575686b23467227904ee6b0c18c7157ee32470a00a8dc9bb18f03a0e17eaeb46] (by decide +kernel),
   curved gateData111.1 gateData111.2 [0x184217403e22d112fa790b61a51cf2ac2ddd5f018a4889b9fb6568d710a9dd9f487d87d85a83df74cbf1ab8a640badb1f87cc3f9d389f8ab057dd99ce81cd24c38959c55ff5c30445a66b3a2784bd836a25057a6bbe580a5a2409460d27958afd6276fcf0b248622fe8a18cc66ba1d6f757c9c2b6663eb13775de,
    0x52739587e8adbfd1e2bf28871b23e7b273f42f6e0f223d5be02befd8f93771b7b5c41b89b7bf12993aab1fda1ad7b8e27edfb91e63b03f03957422f4d453225742fe291a6816a0fe7f2132a54eae136f191867060465a68eab7094f8880c382a6c5271a3556cbfc8831a765f65d7d2e07b546dd194,
    0xcf66e020b601edad45a06211f4299fddb91d8f27e84cd935d354ce16da4d4f8c5c8677c97baaf329767dab7a16cdb128ce33e694ec3fa72d5d96c78d498e245dc257a9282fdd99905b435251a877647f7ae1a7775dc3ba4197b555a0ee8f269b5579d4204d4b28a19ca4eb7d802587caebfbf9cccc,
    0x31822720b413af41bf29c0e6ebe5dc60404684819092dd95866986ae514e5708d91a3fb2ace70a8ca7f3f404f013205aa479a98355a4186deb4c00b77f665cbfb82b34bccdf19fe0fd56c80e23ba773ceb2252c4fceb9c6bf58263dfba3e77ee4b8ebe83694327363637433c30da4c1dc5a18746c49a5038d2b4,
    0x10f62be2616c2449e95bec4856a913e6f436e803f0ac924d57882fcfdad4a5a77dfec53cc0350f63531a582dd2d9842fc28a0ec2611c269f56c606183c0d4d70bb26ec365a9f854a1ea1fa64d0133c46d9e547adf597a2c8a54808c72a7a2c70688103e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch110:TileBundle
    (Certified 35 41 (cell 1280054420482048))
    (Certified 35 41 (cell 2000102420480000))
    (Certified 35 41 (cell 3000160020480000))
    (Certified 35 41 (cell 3840240020480000)) :=
  ⟨curved gateData111.1 gateData111.2 [0x28942e1ae1dce4fbcfafa65721fa76173b634a6676326aee613ed4df4c43798b86aefc0301b7719b9163bb76163a62709d6c45ba968b1ffeeb9b8d24d9077f0a1d1d88aae0385c655138af5af881298d9aa0c27cf2b6f6208074db731cd3b8,
    0x1d86177c08f8e40a543c1c93402f517bdca5f9adf6ce99b37533b9ba4b421832062260c5665f31e71f03cfa083c23b7b179618843b96c5] (by decide +kernel),
   curved 0xca7e2b9d841f9600ef54e6daed4ebddf162a315e625c56ada7331446b4c408b9cbd1eb478f8f9cb6000095d 0x100a402f0a243cbcb8cf7df1d0 [0xf0100ff81096b4639f78111cc9c95ed4b570a2f03cabaa6490e6f816e86695e54b157576c4c3fa9a8baf828ea4a833b25ffed769fa825b5ef30023f84cb0e6796440f8ed8abf0e37df1a882ea6cdb7320e5f2595024fc3670cdb490c0f3612b2d500f3d7c688242155740eb00a1def959b82f6a392c,
    0x177a5b155c176a77bd876014755f96a7d274fe4a16024f1b212fefc8d66fdbb4840ac02f879c83ef5bf7666e46e1a8dfb5589eb55d1249835f81449e21b8d959d61067738484a051773196b1cb7311f1aeac35efb2beedea67bec09467071226000781543cc4314aa721d33187f502ff349aed60c174bd747c92e,
    0x1f054009102cf0e7e66f10a53c5cf6ede9b90476ccaddd27d48d59a00b4a9532bd5b07f747cb9d9b9193cda3c5411d75c197df2a3cfa83ee1510b5fe5238f5484f32b0ec7fb9dcb0b69e71995bc8454405a39d65b75c750f8b7efa5a0d6763050b3a813ebc70f9c65c4f40a7969df504f49c651b6bfc6ebc6320,
    0xc585d0ce515325de02bda3a2971860c6356cb4d55a313be23a0df4a389b0212a24a40a9395ba22db09a4d1df367a40f100d6040b36cdcddcd188187133695541d6285a1d7f5a3cfb3fe87266379a9c33271d2ed5f3a5c0955572f4207c7de6b455580460804db6e,
    0x23b628d325a40166bd6e4b9a5116929c9a70555416904803eff5bbf4428a9a4f3891a5153921e2903e2f7ca3687fe5fc20b7f2450cf9c9] (by decide +kernel),
   curved 0xdc4ac49a5b60c6b9468089ca98bfc0ad3e33593b5c7fba23e0b956b15a139a4fb5eeb6f447541e2a5e476ca 0x11619247516bbc8e85ef88d0b9 [0x2c0ea0eef9fbf6421c6944a336b4dbadeb47db762103ce7266657adc02565a88288385e4410eb3904fce5115aa1d063336b9271762e9857e272f5b755f262dfa0e2583a947cf4d335dad6a7e2d60c059c9475ebbf73e0b7b055012568f24a3d8e74b997ec4ead8135,
    0x60e28409f63130ad67b1392edac402edafa981f92ed69535533c5a137a9605f7d328e5f3212f9053ec7840c1ebdb00157cb17243170a5410cc874e1ac5233cf215b13d18dd9f227aa1cd50adbd7079f1c91d] (by decide +kernel),
   curved 0xf2a24c1db7634e3655127e72eb7cacf422fc7f5f2c3c5f8b4268160df5e4f3a2b924306b8c62a12109478a8 0x12bf4fca59fd63a908a4c69f89 [0x52ffc11bfb5b1f2d41ad262e8c7c931ed0c7c69b086e59c6fc1a223cb34655244594d3011a93f8bb59421c06505] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch111:TileBundle
    (Certified 42 49 (cell 6250000080000))
    (Certified 42 49 (cell 6250000160016))
    (Certified 42 49 (cell 12500500160000))
    (Certified 42 49 (cell 12500000320032)) :=
  ⟨curved gateData112.1 gateData112.2 [0x2e2d3dffef402e43f9535411e07988da5c8cc97c240d3ed3e1e97c1fed0b78cc94bdb9c4018bdd523baf2867609699102a789605b0a469529d822f54bc1bb328637f775c5da8010539bb6c04e] (by decide +kernel),
   curved gateData112.1 gateData112.2 [0xe2434ab86cec5f21981989cb7ea9e8ae6aeb34294cdf4f5a909bfea7107e4e320d38b831e3eef7418ebee9506dc775af99b436ff09e] (by decide +kernel),
   curved gateData113.1 gateData113.2 [0xe3427846dbe8861790ae0998b666ce98f0057e9d116181e603c0762d74eae7805c4a7182e470fe2decaf81e4e9f5fa29dabea53231a] (by decide +kernel),
   curved gateData113.1 gateData113.2 [0x580710cf5521c4fec877edfb66a23390e411603c9695f5761d3893bf82d1782f3b7a00641005595318a3c8be50fb9789ae6238cf444fd36f014e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch112:TileBundle
    (Certified 42 49 (cell 25001000320000))
    (Certified 42 49 (cell 25000000640064))
    (Certified 42 49 (cell 50002000640000))
    (Certified 42 49 (cell 50000001280128)) :=
  ⟨curved gateData114.1 gateData114.2 [0x983628c6d6ce881ad815a64fe06dfcebea42742141f2559ba371bd40e5e2be9b381ca63fba9b4cb57ac3e30a6c31f2095094b48aef287d475e2a671f470d6] (by decide +kernel),
   curved gateData114.1 gateData114.2 [0x7983c058bc6aef890d831bc801c1bc1b3fddfeaddd8f7fccc2fc037d98282562ff80f3e9f3f7f3d96c06027221809fca19bb68dac280f8ca4fc7ed0738a2c834f6f0aedca5dab320c55ccee56] (by decide +kernel),
   curved gateData115.1 gateData115.2 [0x190568c5a15bcb35d2ab3e3982a733329540b124954642835a9ab6199277da87b2615d1175a781089584a53da9b65f4225db36df3b5a2e3ffcd0b985cd7bd31ed71bced1bdde74d5d38bad16446793787ad803376efc51d60c182] (by decide +kernel),
   curved gateData115.1 gateData115.2 [0x4f515fc9525d46e2934ca2c18a09a6ac13cbdd5dff969eb82161b9d9ffa4d3c4ccd8775b485dbbc0f2e2cf17fe835c16f490e9ce697e2259d9613a19feef52e16e376c4878ad2fb1c5156f6df4cc026b3a,
    0x40793c55867576114607ae34ecf7835018d46c5a2aaf24d7f4ffe1ba39ae4b4b663a8f0c539896d68b390c804056afd1fe8a3f757424ee7055d40807791850f72f1cd815a895670738b041b257bde2112331a0d23ec2f3643ea196ff3bcca3257d6eae419f7d90b19df8f66ea,
    0x1016fe60a92759689a99bf5bbda1b023f8529d8c4c2a2331550bc2b00088af2cd3196c31ed47d214d4ba6cb6b01329d724990808114fcbb68c1993835df7a66be999b97c9cfae966579ff138ba36a21ae89a824a5d90223f8e8fa] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch113:TileBundle
    (Certified 42 49 (cell 100004000640000))
    (Certified 42 49 (cell 100004001280128))
    (Certified 42 49 (cell 50000001920256))
    (Certified 42 49 (cell 50000002560384)) :=
  ⟨curved gateData116.1 gateData116.2 [0x552be3efe2c172be1b514f632e8ff0e2b7f6a492150a7a9152f045152aaf4dd8bf25acce3a4dd8de2eb24c826621c8938f375be807c6cf5ade2f0bc3b1489154eacf51195e68e612] (by decide +kernel),
   curved gateData116.1 gateData116.2 [0xae0238d5e6f1e11330856386b0e08935f2491bbe6a27f4aa0fe5e9cd2327169c446a6e234ce9aaf92ba2395e79a51270ddc3ba11945597f528b461576875dce70d95bbe57367e69103,
    0x331cb2f42b2458807599305cdbaf9e7335241097b82a7f8c72fff5e624e3c0e7c2a91e35a7397c2722821e609f056a612aea9cbe246f9442ca314e626818949c9bdbbcbc34b107f2] (by decide +kernel),
   curved gateData115.1 gateData115.2 [0x6f44e32cdf19a6c5f8560bdbee2c21d7ff464c208df30d905ec997e3d485fe42ee2b85de7a4ca8dea145e940d57e4d5e20998a08f7cf01cd21ce2f49d00ee80a1139626df09958b760493b800b1a85df1c9cf70b810ca1b53182,
    0x298c4d10677b71e30e926cb3afd56dcd4829547b21acff2481e2d98f207b56643950ebbecfe9df33720cfef1ad9c3e9077e19cbce8e1cb538f888881270a0b0fe1543169479fae77b59f76412102635b5173f204aab8b3436afd0fc15d179294ef6421c7c8e0af2177568004e,
    0x21c7cd36aa7b40fbeeb732b2247558eeefa86aa42e03d960c75c6fa1f20266f41a1cac35c296315a246ad429ce783233780e78953d13cf9158d72e3d0390acb2b7d737bb65f0fdbfbed4e95be621fde5c2219f77d0e196e1d2bfa0040a5a264c910c4995f03dccbe] (by decide +kernel),
   curved gateData115.1 gateData115.2 [0x42a280717137b92a9ed515396fd30d0cc209f972ef54ce63c7362187b4d2ab10c87f6b61b54fc840b5a60288b9818247542e3d79414f3dc64299df2436a6d1c1f65bf43bee3289fd92c3a69be9507671bfe372bd034ca004fa46,
    0x1b71c9f1c10dd1b707f9d9324227d04b919703e53bf94b215707d88a3071f16d3aba05e03b547a5d3718ff40c71dff18e1f4536c14049ba7851a4b50c5f3f8991a979305922e7d4dfa702ad7a8388b772ece0095287468dfeb1fd946c56058a0d1cfa9ed23a6c32694f0c8bd4,
    0x4bea26353ba11976ad505b90055bda460ab415b1e022001be74451015ba8c36eb75ef4bb037b6c12fe0c6ec0de714396ec8f3fedbf1361badfcf37751abaf513786e81db46ceca8742411aae77347dc41976b7ad44b6f25c0d54a1788908ded1f6ffb4c63f75ee0c675dffbd6e20c5bb3be988484d4,
    0x5fe2dbd618bb5695edba6caeb52d792b9bda421bf4af5b99f7c88c3a75d5798842df95a2253e2987753d2998f3e80b258e115db7b258f826b8136701b2d3a03c151682fa2a6ef59664ac3e40455976f7aa1895a1efa] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch114:TileBundle
    (Certified 42 49 (cell 100004002560256))
    (Certified 42 49 (cell 100000005120512))
    (Certified 42 49 (cell 100000010241024))
    (Certified 42 49 (cell 100000020482048)) :=
  ⟨curved gateData116.1 gateData116.2 [0x6d999f495b492bb8bf6eae8041c366c6c094153c1d534d04b8586711ac18231f726ddad4ca0bc06dfd60edb1a02529fd49dee5a2e1819b88078b20468b6022c98ab8804b21b7cdccb85c720f5e0ca7717cee3596afb23b80d63a37fbcf80a,
    0x1e77e6beb8210323bc2adc6737ef6413e5f35dae56a022ddb34eec0e4e68a2b1da6839a5e01beba3ea90abe1439135c4a81b0bbf8fbb487b8ae93391e7a4b5a1d28737d813c8b57a038f8b9ef767b01b50344c43e0a0b03dedcfa1b59f1b5d9d6258f4298739b09b18bea8b18,
    0x13a2f3fd7b1938fa73e08972523d6b9cb1d938426efe33b704182b1b2b7447f80c60a6e1f44f3fd1d035499d9553ef05a80be378a6f51050f5c621834b1ed42963399bcd1080ffc88edddcb1ba7678be8ce24b5792ac68ae6f629d28b4847e1cc26bd52] (by decide +kernel),
   curved gateData116.1 gateData116.2 [0x53637cc34b5179c28f6f5e9f081b4b17f3364002cb6a1407194e90e148017bc54cb1a678c38ec400d0be8a68cd9815b86bcb66e639b01a3c048ee7397375458fc44edc65cb452d01ccd90eafd5cbe05f21e5ca231d02d86c4b617d05fa674ee9dfcdbea333a29ab4,
    0x32c38f7df5977a8faa0e7c6a52e61be780ff2c44399cd45ce9fcb31cde8c35e3e4bf4c60b92596830e18ed977c6efa987c80db32ced7b71b53deb49c218588d7b7d2e5b32212a8e6b8b5dad3116f66e0ec587c689a0eb66ddf73fe62169d961f1f980dffade965c,
    0x12aacc472b4f5c0412987b9e207800271aa8de439d3fdc26e016877ab85ce42d53fedd53e8ea8ab880620f8e5736372d2a5623c326db078efe626bd37e239d0f44bc109610bab3930604c236c78f7017ba108fc373d77767833d444fb1e5eac0a165cb655837b4bf9b4eced93190bd4450,
    0x2c42464b20b63f9a2cb2f3c3d7a848ce6daca49745ce6c7a9e440e7fce62ecb862cb02458f45a555037639db1b57c598f83c2d87098ff221edec5e06c488312befd05f60bd5c97dacdb264e67cd86f8a98318d84481f25aa65045f361022ab2433f91fd9706f30885a4eb818c595ba4e49d6242e9ba,
    0x518b8c1e29b6b0bc50694e3f70adb26ad0d4734e83af66916406f342765e591c2af47cd5239a38fc96d46a7041687a79e6a299ffe11c7cfb039ee9a7b83df6bb3fecd2c877c56ba8ed34ae7fb7f9ec1ca4321725d264fe35a453428421cafe6f2e7b827b65213e35901bba4bb5f90292e17009ac0cadd495c000,
    0x11b35a5a23fcf3ac1c09cbe3782201230a9df272facf2984255b02da48fa4b0b0fd796d3b3aa0106ce5c88e44784f3f84a48f81f0549803f642afc467720b7cdf74bbe114da8e5ec22ce7bfb6bfcdf40f1ce16333b2657836751e748de042ab88ba9d7e69a56613139c9de34d4d2754d77f7b2fa935832c13b7d50f03b06aadd87087dc27243d79c,
    0x1d3c2bc6187469aec63950342a989ecfeefcd01291ad3bfc65e1c52ebafd0c8b64d29c8cf6b1afcc064d22424591d395c20f88c4647d103f3783401cf1158149afe1cb45ed9282aad1a820c09bfa6a678f010d597435b08ca0a2f645a16dd7649b486d76b67dfaaa08e01c8d6] (by decide +kernel),
   curved gateData116.1 gateData116.2 [0x4b1b5c36f2f930902ce808c0caed80a0f1f1a6df64090773bd5818e169e68210fa5717f566a251b8b99feb18be77e253072361b2cfde90777e1499a44be21250fc7004c3647c42af80a888c24f634a0e1683b677e356452664c863ea448fac7636a286e4b316eb7c,
    0xaaf0fe93d6dc55a9a3f6c82a140c673de156bc8321b524b7f21451a44225e9007122f746cc2eb5e9fe03f4da275e24a943bb287582339efe2ec083204fd2030864bd0b0865010281b81aeae5c83e2f39fb4978c48aa97e36d5d62a86bee7a611a8305c9b406b1e,
    0x746d2829df6216f7b7e1068772232f5008241e3e09ef4bc592916418832446897dc704c6c45de58e40f38861cfab12c71f6c02ec58c538e5a97802436db9df5a1a2f99dd503edf2523316c21af4b52278b2db38e33f65095f2b17043224b80e98c1a57cf6a8d8ca,
    0x72a3f9fb10da32c44767c25459abda0451d8b88ec4eb1e6cfde237983aa5fa6bd5effb66d32b679a04e2b3d440e0c30a9edfd5aa3d2c982a790d8db08da821a99e12ca] (by decide +kernel),
   curved gateData116.1 gateData116.2 [0x4defca7f73d2c928dc5b51f719e3be6dcb8625c7838e6526253dc1606b0149c8e890e644ec926341712ace86cd061b71d942aed28ba150aec8af71dfe7055da3df5100ebb7f58cdaec074f1de63df1e009c23d620f10b02da82648898cf378f94398f242205158b6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch115:TileBundle
    (Certified 42 49 (cell 155008001280000))
    (Certified 42 49 (cell 155008002560256))
    (Certified 42 49 (cell 210012402560000))
    (Certified 42 49 (cell 210008005120512)) :=
  ⟨curved gateData117.1 gateData117.2 [0xb1f084a8d95b5bfcf6e1e316c73e666e0dd1990b5b27c4785b478141d8a26b84997a0c12847355f7e5acbad98e31e037050a11888f295090de5f30a047a6744494a3df6549344d0161,
    0x29b648ce633926747dc901c296bfd1bb79660cf9cbbab42ae33567c68c712222438e95434c3da24c3cca72cbbe36e410cabe3be2bcb667b009c77b6c754084a726a65d2] (by decide +kernel),
   curved gateData117.1 gateData117.2 [0x715c7c1cb0f3ffb2d78dfffb1f9fd83a7a3a77a58eb9d9c3e00e9290aaa6cfddc561a7235891bea89606941272bb152ed4897d503c6e36354f3566b793448dc0241cd1d2db5b62385e65c5e6c0ee18932c11ef7a9d58bfc5db7a9d3e27346,
    0x2c49c8b75957e98b0076378f2b059dfc94f94b72eead5ff969ab9380ce3af4e8c8c7dc7c92e53dbf36b79e198784245c9f0e8839ca849a4ceccb682f39a364a1efa024ec186ede483e98501f0a1fe237d57a9494ac34bb8a5b16ec9df1b1cfff,
    0x17cf20e303efd6ccd29dea11ae62f643904db629c3e56e1182feb994658a0539628240aaef59d46c82a024db6505255f757c32bd006355bf77f5293e3a30ab69bc716da] (by decide +kernel),
   curved gateData118.1 gateData118.2 [0x7568a287c96bf296cbd1224f903d91c951670409a0740836f547c14a4515e1789d5cda334ab848cb7ccdbaa96ee1d6ac3a4d608fd628678d16c0179db576aa3df2ba768c381c64eef091a45898e920767b2ed28b2e619c656b60678e64636,
    0x220027f21f883f5549db095a8952fc63726709a9426fb02651ccefad6be76a7e13a35b428144ab8636def15a7794398a4154de61006123c6a3d68c97e1959f4cd35cde112545ab5c8d9af02081cdb99c3b16771295c71b13501bb6d,
    0x21a1924edfbabd339c0a5c092ca3e555418cc72ce91cf62867b9911563590f41ae75926329f251e3bf0b635b977542d57de0f798788ea1f153e81fd728501c12e46656e] (by decide +kernel),
   curved gateData118.1 gateData118.2 [0x54c33c851a4f4351f2c0bb50fd528289ff2bd3717d9b7f1ba170cd957050476ce862d547694e84850eb2dfa3ed3c1f4bc107310555e563bfa8ffc7854d854aada9bfd7c84b5b828a54d0b1214d1ff21a597866a1938099aadcd9951e300a462fbe3810560d78d152,
    0x716f933ef4fc62925219e75b874220f501da590a524aa20a083c9267fd6c8f5374eac8bc2b0dcc849558f1617ab66899bb21db79e5b5e78b7d27bf6084b285a7c3f0293b7e01cd1b9f4700abc954695fcc3b8ce445c49875eab57125e60b2f11f92f3d18078ccdc45f4813bc,
    0x14557810fb56443541d69066bfad0ec4ad93480cecb2bb4cfe160abfc41e8f9cfba1a7016956c487c68348304204b43f142f014807d0b4c6b57ee90b49740587a07ab368be4b5886a3e3ca5a18d4b8a8a8e74c5ff9ccd0c2647f712bcd0db415896c4488ac6671d52f6ce7b52,
    0x177ff53edc1a3e6d6912d1489ae102b98d73999e0198c9e0b8836455b4b02bfcbbe289e7a7bfbd3ba7cc4e507de081697e400d6f893412ccc15e03c80162b265c6fc589902a0241a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch116:TileBundle
    (Certified 42 49 (cell 320016805120000))
    (Certified 42 49 (cell 320008010241024))
    (Certified 42 49 (cell 320008020482048))
    (Certified 42 49 (cell 680025605120000)) :=
  ⟨curved gateData119.1 gateData119.2 [0xb7ccc8c6378b586dca2cbccb0eca7decf2757fe4221580bdd4c0e5877fdb67cdc8c9a9caf584c5af0d51bcb3145954e1ccabbc65488038cc6459196b82c1d8694e2ac36c2dec67e3dc5bb2f12cf4b7e37616ce1c0c4184d852683b0793f38d0bd67dd191f961554f7171c5c582cb50dcc0,
    0x1704cd7ef5590c5ee186e6cac7d9be14ac54a4a99c919eaf4d57307e825aff15539c392b3e26202ef0c69a15103f4f2ce270ffdc84acf6b182db1fbb95a3ead05660855832620a85d4d0d8eb81b37da26e6efd27b15d61135ec94ebf3cd72d06ea7e6657431f4c19fb6c7450cc57d9062901888994c,
    0x66b0f6c06bebe6cc11fdc4872254aea4873a496f41c11326218e147cc34505103b763762e85c8250f124e5be97dd563c69fd645ea0670e9a5601415f31e6fc903e55dfa67e5617ee77d9c24d2b857a75a3d3599261327355a8d4877715e4497e6c9fd4cdb14eaa7dc6863619c93,
    0x592b8868611b5ccfd6b5d4bf7c00fb1f1e15f4bc01c8d2a4a44f8c94c808d71c2683e9c4dd34f4d6b86f293f0dc94de2e808bf7cac401b527f7e05277676b46b1283852b5038978063c32a6fa97726ecf4df81c62372e250cd1723a395c57eee718d6df19,
    0xd4e67b1a14c3ce56cb2f6a6570d74d0c3fcb8ee79a783adec79f0a74f99bf0434ddfa1941f81ed1805f98000dbc5bc9530db842ee9a] (by decide +kernel),
   curved gateData119.1 gateData119.2 [0x6bc15876dabec6019981af1bc253a17ce67ca108202b6d54f64403dd655c0dee583d3551dffc5cbdce06a2edea659e53681dfae3d1fdc6713b2f8735b6aa6f4d99b4a1089dbba8b25aed39ff4163bf14fafc0efaa6491e8bb0402018d080ecc2a5d7182b96e50b415666e20c0,
    0x5004e1c03642da20cf88811b929f9518235515c1b428f9fbf8c8537f814d068c8730b4fdc01c5a6bff88204a6fd67439bc893faab69f5f387f84626b3b4723ed4e167b22781144a230e352e062f3ffa629609f1edc983b49e2596571bca5663cc0a601111fa3b3469651238,
    0xc671da94f2142072aa597c010e75cbd271a0458848fd7bf690c93b1dd688dbaabc327254858dcfe931d6219aa57bdc1ead26831aca1042e2c042a7053a92540d0668ea768bbe3018118c92213eb59f51519c072160ad6e85d5ac5d823320c3e2fab5dfce6ce00df85eda62a0,
    0x19becb3cad291762a59438dc7aaaeff2ab33fbf74796cb163d57860b48468fe6ac2d6a3ab72d504fea9bafa450bdcfe4045ecc169fb023e043fe4f6a05de6ebf821569c0c363c13a81221771e] (by decide +kernel),
   curved gateData119.1 gateData119.2 [0x342244c04d78492734bd2dcb63aeab3ba2fd3bfa87f2cacd329058f80cc1513ef6edc41f5e726cfbe5669c11789a182b8e7d0e60d5e012eb3a7b9703cf5d81b0eb9565225d56da74dff1984b35f279a535831f819ba0b5a16bbfad1d0ed8fead5bccc72,
    0x258c0d9998bf25f4bc8d57d9e0bf2dd353c47091fd0bc54486be35b187c54b204aeb9312b213ce193f2641d178d5cc9fe46f8ff30fa] (by decide +kernel),
   curved gateData120.1 gateData120.2 [0x2690764e8b6c57c38d732ae86767b7c1aedf69f367f3dfe78ad20f924fe35ea19f4f55cbbe9bc78c0bce647e25c61d75f369a5736d9cd0ab8c2482b73b72da4c3389b2d0f5a3f53cc54ee7b544235d27019339dc211588d4901066e9ef6b1ae0b872d128e43ea55ccae4f1b9d3a961aeca58665f9a,
    0x211a095f3a68ab07ea620d5e80a3dec4852f028aad1a93b99de511acaf3b366f6e850e748c0da17614a799ceb49081d30c2aa0d4ebd88a28f3f4acbb94c56722cfd9afd8fcf3a5821293f381e0194e2e98e6c49d15e9fc28fd9c407222aa3f4846140114f4a47eb5a9046a62518704c3066560242072054ee778f09dcb76a434d4f91b8716ae608,
    0x23c0e3d324d5f07bd17ccc592cdf35c1ad283c0c53709fe1830c6718932cb2140e8946c4836600d0b91b13acf6b34117e6f498cdeb35bc27b452be541d635b93ed0d19612a0f4a27b9d9ed72d788b1bd93d7053709c4b72d1c23a1aa00edb01a23d43171e2ceb4b9f81695835b2873652b9f2bada97e89bee40e3397da39ad815dbd6c,
    0x77ae5af59cde9740cb02408ae77e6dd191d504cfd872b0f87ecbf2a739168fa28852d60c571ad4cc65c05d99ff08468e16cfba66e0d9a09389a34e6e63dc5345b18164c481197af93615416a847585899a64fa279d00f4c8d8ad9b06463fff529b615d5c6a185658fe2159a4fa47b298b853bab3416c3e2e08ce14a2c91ca8cc43502553bb3b22ac9ccfeba6,
    0x240a0c7d378b589bfb2563fe654394507f211a17cdde62c04876116b805e968ba95ed029552c221818a53d39045af0c6e071083a0367433c819459c42d0b54d42cb903e07d23cc8ea41a12c2af29a15bdcb465a91a0e9e50fe91da8901ef8acc0085173ff13547c25823f0be4e9c2fd9b9f1dac97b9a708c2c38,
    0x2638e4828797d22458f0838412eda11b34c803d89f4654f9c37b518d0eeb58b02abd80816c8184aba4b51c8e04222c84a740146a0fad6362bf8b9b25016ca06631ec417755eeaa5a103027f65318fd64f2214d142ac0ec17fe4341e1c14457a2b7496f406775e33691474a69cb4260bfd13e45ab4ea,
    0x827cb238835c3224fc700a26bc6fe9e12aebfc4cc9d3fb7860e3933d308cf60ff51158070968d17bcc04b2199ad912898b3a0c4fa04fec8af00fd44c9f6bf4d40ea6966392ce5ce5589b63a5ba9ea06ba4a4be211514cff868658f2cd0fe0fd1c65907d79c48bb94298ebfb4f47,
    0xcf9e6992192f8d27811fba69bb52f1bb4442278c16d59490417271660c05e46a5186b2555149a4cd8e6cf29193533feffb60df00459ccaa36f2b4f31dd16046d28019514344ad21b1851992558b324081a3e52fbdca4d9adf662] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch117:TileBundle
    (Certified 42 49 (cell 680025610241024))
    (Certified 42 49 (cell 680025620482048))
    (Certified 42 49 (cell 980054410240000))
    (Certified 42 49 (cell 1280078410240000)) :=
  ⟨curved gateData120.1 gateData120.2 [0x629d850d376c70805d86a63f9877318e7849d53c0708fd4fad618bf9edaec953c74e1eef3c42b560139334643b85b8c968945c05aa1f48348ea18a3903a83d7c39aea8cfab1ce76d671421417b384b94446e693ff5df7b357ebe15358322a773b43bb0f2947aa6d9d1de733dfa94d1678483faca91b1ba31a0b6cac1152223887225a7f3a0da45c318d87b11a,
    0x63b4e3c776bae307c0fe31148b7e40163322e33633e806d417485a5aa463c4c2d2088fab43f5ccb0d796a8aaa8fe47c64a805a8d82d6c02a4084208908d87b361e4a71b346f087b124e2fecc117e39ea14be6f62376f7a1410d416e37b70c71d27418b80c57a366c36384502bc15e17d1b166b090379b89d1f974c5b84eb9b6b9de82d53c14e4e327752ac45e,
    0x65e3ebd72a71381590e80362bfce9c3393a1d3e513c79e68122af9eef27c7ccefb9d8b76baab940a7cd08e4be786c7adb93f3598d9b4700ece9a75516e0d4e5d776974fd74368844e514ea28f461f38c7211f3518ebbd1d6b87ed2523489356ea253551d24a61ac579982619ec7bd41d2d166ba0299e9e14c72a12bbdc7fd2d7467cf3a7f1b85b77535dcbff2,
    0x670101ffb7508631c0fdcff4d6024c15e52453621b995fbac71beb063304867057b1e2ac68f1028344e15e788ce01749b8f22e6d6b078d084ed3c8c78bf48f2f33c6141fd129606984782987858688cbaf4e1fbf1a0ab79a335939eca1f691545744860bf6b1079678adfd04f71aa5e11e07f8c95b1009b75415ebd93f9d624488b803e8cf70657ae59596f96,
    0x485856905528fce6f0c436fbcd0bc888ab637d19b0bfe60a2b5792a72a1d5053a5a41f8b99c2c4fe18f470c90f3100e509836707439bba3509e52358a0995191a078a5f6c36c7973cca77e4b708145bfc85f5a844481518df63fab0a43f9ab3d866c4640fb57d589cbf6d7c46fab11aa6c368d3c8cce53d0fcd49191f23ce646eb7e8deb8fd5501a,
    0x2fe055a6536d63e2deec4d51f6ad93ddf5c2c5d19342418b4d5a078a6f3fa402d55928611bb58e062cae2e15cc4cabe4b4fb0e9ee249c8ba51c7bbe96f6e7d61bb3644f3761e0ba18d642ec14c6918ed2000bbe96f3ce26056788e4e1cdcaf0d1f70727e7d072d7b31b4da9bc2dd5e88f8975aed715a32f827f44b9f6c94ab7bffc9b352a92d26,
    0x2bb997889256314c12084236e43550a8133a3ab98e1f8bc0fe08ef76a71f92cc5ee6ca2fb646245c94d4ac455fbc50ff35cd97d7deb21d235b1d51a9e021c050bff3afc19de312dde1ef0ba8eca7f66c9b2bbb30b48fefd910f4ca2d984d2b7ac97009c5b4883cbb7f0b92ae464cdc0222dc424c76b273e5255edaee1d51969daa3c12aab03b9a817a54d4ee,
    0x6c36d4ef3332fc03e558be14f0f3f00604aa27a9ca748dc2de96b7714628405a75a53281c87fdd5109dc3af95cc1b2f83318a27269ab1287122dd29c5bb95df873806b540b1f95c8572a5ac9cf28e0ff399828113a0fe7bbe7c521c578fc9048c87615e633675c3f6e7f14dc3d00f13d79aec1031558c845172f64e09b0b764daab626d93cd51de0910914de,
    0xe826a6ab5f82dfb2c490e8077f1f75a39b9b6be0607bcfe9976f7073203170ad7e87fb3b1cd3df5aa3876c621903e06a596b5aca3cd3a23189d6e8b1b51af38886bc75fd3a3b4287eab57f7f75d51c207618cf73c6f2195eb8c24cecab14a9bb4013ccbc2a54293ddfc887cc,
    0x1047798d158696eebc61b056ef88fd6554062bd5a616863b7cc7dd8679b432ae2e1c8125715030c6f959e6d0e9ff1b64fc514eebfa479b5e2361f694f35954fbdfccf4e] (by decide +kernel),
   curved gateData120.1 gateData120.2 [0x706e8a465ae589e7bcecfb990bbd3357d57d0f90dda72c45b9a61462a36d9344d14cc2d8ce01e6f1b40cbdd9a7ca6e71503e17640565e24f6a927621931c3ff14cfb214ee2aefca0a99324d075d4047cd2e068b4db53e37215545b14b92ffb8cc27bc7e6f4f8229d7578e6f36,
    0x5e3fd9e3d540b6f1789786a250a6f320403d067fe98ac7b4fc4d17fb7267a809a1a2fa0cbe08a18303ccb6b4d4ec7755e9da753a2d0b21ec72d9b93e9fb8e0127d7f9e6c17c3a16] (by decide +kernel),
   curved 0x2a022344827ce31e2e8e1a0f91a579498bbde95de3e546d26d600272f4b9fa0d1164f4f18407172c243e8d355500bfb26c36 0xef504b12f58779ad5867a194e [0x6a6f4f644aa69642008b6b35652e4671489c3af55e71616f3cbbfbabbea42029d19982d45cea8e87091478cbd61327696b903c40599aa94633ae466e61fe8aee97d968c8f57806352b578d73bacc24f13c67bfa26d0fbb39b3a9de38f6b929c3e30ad5d70cd83e4e2aa5883a13c0fbe746cbb4be991eb26450f7bf9b5610154cdbef2f051045c5925ab15a15c,
    0x176f90134ee992b367c4298dedab0a0a6c309172e20be4cafaac2598e073a7ccadfb5d83d45056d02905da1ea94ce49d0b74ac3c26e9ca27f73a3ddf1cc94f7f03bb477fa78feab51e2e5617835aa8b12117f1f46dd515dac16882524244cb6dca0947a5b044bbc3b8cd0d36f07c4782cacc0ffbc6111f1116d4a89826c7159f39c8e31ffe39abe,
    0x523e83b77c471922bf74a515bd50dfb1d77e87c20c91f6662c77b798dea39757e075d6d98a363abae85b888a1135f46e7989a858684c8cb274d974cf74353ab2899270f8855b733bf328efcefc842c4dcdc87c98c80df04e42d92bde99ba933381606d7d5877ba371e7695693d4f2747f7c4c2c29b250099e73840f8b06ac5cd1559a18dff662da,
    0x519e4c1c2c320afef270ef24c5c08406a4b98ebd689349e287117ad7e1591d4afd1f9e240e1d83b85f2bc2340068a351ac1deac934ecba245a635b9e97cb2b871b06e61497b795e22eaed09a83e6d37e1844aee14bb1836f0aeb2b0af74fa4e7c656b829e34edbe67d] (by decide +kernel),
   curved gateData121.1 gateData121.2 [0x63ebe3e10d259b9038dae20e49a5c1f74179004cb0d385c16ee53d852b65f7737638b44dcb05f62c92da1193656af08738268e57ea0ca51bfda24c57035574cb6e84eb6d764b5aca245b05fb42d38a00543eb57432320100c756c3c64cd843545b85ab66db6675c3a365bb2c,
    0x8636e440b96645d4163e57f98d006eb78a82340945d6a4ee482df0178ace7a198cef1ea95f745035a84aa9c4065492465295a0033a13d21f0c454a0b0fca94a42987ce4f04832bc91734f6e9ad5] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch118:TileBundle
    (Certified 42 49 (cell 1280054420482048))
    (Certified 42 49 (cell 2000102410240000))
    (Certified 42 49 (cell 2000102420482048))
    (Certified 42 49 (cell 3000160020480000)) :=
  ⟨curved gateData121.1 gateData121.2 [0x4ba527c528e6ef58b6471439863ddc91af8d8be3225d989dd3932923314516085b734c3e85c0c171c3482101a2fafd75517a52702cc2da2aaf8081a99c53fb83141603cdc974b49843aa0502604e5872f5b5fe37273aebb27d5178c36dabe1533c646187460cc9b8,
    0x30bb7da23cb7208d995e8c88421890e5718b71ffad2b6bc41d1111d1998b6882e1bd57f7916e8f92c7f83529b008ec1906bc6aa11bc9257767fdb5e811d7b9a07441c89ab] (by decide +kernel),
   curved gateData122.1 gateData122.2 [0xb5b3f878f8855749edfd5faae98072706a8318181647617e36a498a19d882c0cbbd3f14d3a9f942d4280ac53035b402f2e1cee230e77e32cf64909ce7a58491ed6d75d9fa7c95fefd3487343e92d7228e7d9e38661bbefe15dac45e91cace59dd91c475ee4d9db4b965bb3beb9a0345946,
    0xa27347893c1be4a8c68868c6394bee1e0b69871d9f3da9b2c1156b2ad404258931a61b6f1ec9db37a10abb63f08bed2a0bf7328ca1e069433c68d3f4930333bae5a22823dad0a7a3d78b76609c5a0f941cded365bf597] (by decide +kernel),
   curved gateData122.1 gateData122.2 [0xd1fdc4df34b20e44695efb8ce97e810447dca9a29fb19ef54936066d2300d0b2452e4c6be39c623bfb63a167dd28a12c156705f9051f27204454b6b4f6393584d660f33685252910c48ed972bc9b1fca639] (by decide +kernel),
   curved 0x31e9fb427fc1272d53d5bbe5fb54f18cb49ce1076d3623dd9391f0403f0bd13a52fe55a8ed4dd035b068e968aa0ac0719d21 0x1172603c3e61f55d55015c1bdb [0x43c83ceefd52668f9e409a9b721ac973be94627e0ee6ab8fcd7b23c5ce07f98a9062af64849a26e21e8cf5816d8d55f49a26d592b1ff5810586b609437e876faa2dc4e41c03ceebef080ec83fe88ed49a3938968631a4f817af4b5a8fa6d1ad540d7afcdcdf95839c85d74e82b8b793212edfb743461e3ee9bef5f4d898a5186fa7a93c04b2ee406,
    0xcdf02238226818c0a4b3ad4b7bc98704227f2f26179bc62c80231a529d6545b167377624b2a6dd0715398e51f836a80122da7ee5fc854763805c2fca500bf91671877d742a5cb4555bcd6185b88c8d602f9bbffe89ba2eaff936e7ebf2d63d3e688f2979] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch119:TileBundle
    (Certified 42 49 (cell 3840240020480000))
    (Certified 50 58 (cell 6250000080000))
    (Certified 50 58 (cell 6250000160016))
    (Certified 50 58 (cell 12500500160000)) :=
  ⟨curved 0x35df1df9aae34bb5a9182800509f7257e118bc296dc06a1efa7db88cee8f3efb972e00196413ba654a2547a59b0bf9aa2841 0x12d6425f4cb7aecf4ba6cfb64d [0x38b7ec9eae63580c77427e53af15ce39cf6d787eb2e8d4a253409e442bce22f433809075c098bcbab325d3912deb4333dc3f] (by decide +kernel),
   curved gateData123.1 gateData123.2 [0xfe9ee1cd32cc010e265c81ec785d58b1976282bef8760c56c184b62ee3045768d63d629f001b2ef2753cefbba07274bda0b8a48b3e6db6b161fa262296f3e412cd041a583d43bd6] (by decide +kernel),
   curved gateData123.1 gateData123.2 [0xa3d60fdc4b3cf332fcf51f827c1c4845cb9f7aea48c0b159fcc075ab240ec5fc43bea8c842c434674adb6471b1e37a2bb0528799fd6] (by decide +kernel),
   curved gateData124.1 gateData124.2 [0xa399c413b94d582dc56fbd2ebe8af7f2bf192d2d769372a5b55229ce42b6983e2cf0e0c61644e8dd81a524b9a5e38308288aa66b6b6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch120:TileBundle
    (Certified 50 58 (cell 12500000320032))
    (Certified 50 58 (cell 25001000320000))
    (Certified 50 58 (cell 25000000640064))
    (Certified 50 58 (cell 50002000640000)) :=
  ⟨curved gateData124.1 gateData124.2 [0x3dddb4f19ddf85a206a70984cf8395ab3b274e988af8653ef2851c12785e1c4844662933278d842cd4f5f444097a9f5ea4992243df2dcfd5a3169bdf2d33e] (by decide +kernel),
   curved gateData125.1 gateData125.2 [0x3f5cb19719260cbc7d2f7a3278be9cb8e36c7b0bc8784d2dea19c102715d6a574297cb8c96ded05e483feff9779efd74a2e7d44383f90e633ab304bf70696] (by decide +kernel),
   curved gateData125.1 gateData125.2 [0xd77550b94cf2e27d0d66a24b20991adbd02cab30035d61cf1537be0da4f66c8b891620b6036a9a9e658d4e84bcb6ac3ef48e514a16cdda8d08cffbd844ca1b8888f3112fbc97bfd7618325b9af5b86778d880119906] (by decide +kernel),
   curved gateData126.1 gateData126.2 [0x60109f2fb6e73b4f02ba8ed1a7b59dcc08c2f13cf79a2309708e5fff74426baefbf7d93dfbe18b7afaeb62c79bd79020aacb05a64039a620b1b2298413cb8383fd84bfeffb70efd80f9db9705a15cf66b5930815bc8d324bab13c363f9400b17137342d8cb692b4e287617e46] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch121:TileBundle
    (Certified 50 58 (cell 50000001280128))
    (Certified 50 58 (cell 100004000640000))
    (Certified 50 58 (cell 100004001280128))
    (Certified 50 58 (cell 50000001920256)) :=
  ⟨curved gateData126.1 gateData126.2 [0x8364b5849808095f5da8b28efe52a5122cdbea1d0d5682b13ffdca03d64c8e6367d61a03ede9bec1a25ee240af795d43083580ef0d0327805cf6d28165425c768a9a08ceeca91fef04d210ed3fa241ff9f8db20c17e7796d9786,
    0x6876301a3d6e60b62cd6f105c22dfc2b464d9a305ed734e396da0349001b3e1dc9d16d2ff442d65f4767c139f8741aa0b4b7b352d2b8d8d7d0cbd1269069d07d271a8dceed59b2f486fd56dbc3a0a95fe7ad24bc07990f451090de40540f1385c10e4882932b7073e2a716723bd9189fe155b02ff44,
    0x7dc04f2f2b2029efe39aaff6a459c936a952d504ef7d8b00e8f899c11d7762f04c55bd24182b7686b4f9d138a9f35a31a6190d861b4129c133e2cc38991e78373537a12a8a708a06296a65415333653049fb6c12e6597cb800ad32cdd1940dc6ab5ed06f860076a8ab8c86409a4fd7f7b1fc20a2b06] (by decide +kernel),
   curved gateData127.1 gateData127.2 [0x9713e3f26b4a82abb5dc466f38f0a762b55ac0c2c0d660646bbc0e5d951f04dc187be3f46f71192fe03070353081d113b3adf80657ba704b372a70f80e13c80e1368cb662a9d4f3de2be30241331854bd6] (by decide +kernel),
   curved gateData127.1 gateData127.2 [0x1139517e92d7c7bb8ebbb4c351a1253ab791a75fca2139631513adf58479eb1fdab805ef279711086fa05e18791d98321355ee8f064d1df90d220c5838e0c6891eef7a8c90941fbb4d5319fa4da0ee16a1f55,
    0x55e58c08ddecfbe8d4b25b248ae0c0e14117cee81664dfd3594d0a9f6db6aa04fd2ed63a3b8361b2c25daaeb63b73a31e20b9d7343f0ecc7535a2b405e954318a17ab3e3678e210c66cdb6ee8b672018e2] (by decide +kernel),
   curved gateData126.1 gateData126.2 [0x5de0f19e938918c68a1bf85f0aa7dd0f96dc1dfa09acf94d2442f0e2ca4f53acd99659ae4a83abc43f35a8f5a617e7bfdbd3a93334e722fb6e6c4022e2301be61fdebefbcc2e51596a0e1d6090baa787345f8497a350d2c8d654c6b4e1104,
    0x5b92f62ad48630882f7a5ca4b1b62aafd2cd2f5b7184b6d7b2b07d85d3d7830a9549d2b502f99c4758d9421e7d28c4ecb4fc3577a612090d060b0bb1ea6ea95540541976867c5457de64124c3b94e7bca2b7edf2b8e126eb2b2e160f6de8c2156bba6eb7bc34dbc6a5f18a60127d827233f67bc589dbfe0cfed2,
    0xf0d6cd12e6ba1e0d3ac2c5f52d542c60cd9b87bbf3a08f46948388f92468a104a91d04c06edae516fcd6c7feb0c11cf3ae4bed835a7f739f9876216b8ec94921990587ed821b1925ea9f60cbb94c8a3e393eb97fb4ce1c4ba1c67be95b8f6bb9d5ef4e8ecf7ce569b2c66cc0f25650b574b6ff21780004db7928505fa51fc1d3ea367a,
    0x526284d18554461374d96a191d72b5cca56c6a870db7b6f7733a539893d3b4157a064585271d0f0e3c996e48c8f4837c3ca127ac27ab0f53056baca07774eba1f825b700304daa39d089f0d95a3b1691de6e8592da2fae272ceb34a264ecbaccd39bd46eea9e7d26dc8877089234a24b1d4da7d1836] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch122:TileBundle
    (Certified 50 58 (cell 50000002560384))
    (Certified 50 58 (cell 100004002560256))
    (Certified 50 58 (cell 50000003840512))
    (Certified 50 58 (cell 100004003840512)) :=
  ⟨curved gateData126.1 gateData126.2 [0xc78b37555102dd7c4cf51a610f1a73cf63342fca7936a6740d12073b1890930ee99d34e9c8b01ba90c56b3e18de4f8a789fc379bea4c5bdc42df69faf8b3953777f6758c9ee70c7b0aebb84247fcc4e9a5bc0ea62379258e727e62c994578a94c5b2e35f019f6cdafc8d6936,
    0x57196669b8c36e01b8ab92c8d7dde9e1fb620219eebe9401ad60c48a189d9fe062b652d85d3ff5a7bb6964259945aea8213d3df2ee0c27d1b7daf9564bdb7d67220db739871dc7fc4347f14046de4fd92dc96fcd94488bde88f9512fbaf323de55c3f6edd575a28999b030adac709525b1445260a2754278fe1899e0ecb66,
    0xa2dae4d1a84cdd2a129956501a7b6f0bfdf4d90ef8c2916cb316bea6a2ca4a29f3883af657bd71a1dbddce6f70be670acd5778d8a7b5a78a8040cdf3ccafc09e47befdca140ff08006b2e2e6e2ca33862ea518e378a8a159a56da4316be7bd990a5ac116afbee3e2181af72ba5f1160a7019d13ae2dffd2dec96d5b342079bb52a30ec,
    0x5546edd18183abbb60d89b145521c8b9000d46a329928e52a8825cddbdb7a0dbb3d3389b1a21f4533a078fe0164006b697fbdda14ed38f2d5f6a9011ab651060f30f526c7e78fb8f1e1e78736f99abd1898b61aa079f1382c920ede70130735b5beb130fc73a794f41d5b482a78f44b74d6d8caf196fda6bf4f6] (by decide +kernel),
   curved gateData127.1 gateData127.2 [0xd1a05fccdebd9837bbcb5f8bc05680e6bea0cb320816eed30a49f14669a024aef4204c516b69d4b966da19480587dbd468d4f24731b100f45fb71476fcf579c3db381483624969a16bc0e0e12567e7858e3a3bf85cf74499ee88d950ccea9cb3020305766a6552e9b33e1c64,
    0x60a840492d5c9d90a7cda22122186307d2fb6018ce88cad5ef40fde6d87e79ec7eadcf3021caea029a5e5ed4ff4b989eb67905f5fafbcb770f345bdea608984792ad9e74e913dbc67f3cf4da2463c4f1b29f26537a1de9e24f94cbdc712efba98e4af0a041fa4e711afb101fde38052e99b36f298a34b78d526692dd531ca,
    0xc14bd10bcd3188b8dbe85d35aec1a8940ed10cdf9185cc11e8459f7788062719e3a17326ecc1ff262ee681bb2e8781d410e5aa9e2f995bd30a23ba02ed6a057d7399eaf07e52182515908ffa4230ac6615e2ef4378a435587186daba1673c501487dbaba0269beb2ef09b45bec3bfd52bab31f0bc7daf66b78934bbb748b3c3694fea2,
    0x756dce32eaa33dad196326e6269262ad39906606743db94c79bc019ba781b419a36711c5ae58efa25443e116c18223aed1434d748be57652bc9ec86e8e1c5685e597228573047a1a6c76f10531a2223146d6a142751ece3b3b3e] (by decide +kernel),
   curved gateData126.1 gateData126.2 [0x778e1cfbee012bee36c8139a0150402d057833d0ec990ef2e153d6fdc37304fc12652a3085290dcfb8c1c23ac5e263cd5000921b2d60c10aa540279df14f95cf85efae37d0223c055e3ad5e23fbc68825e8ad9fc0e073f029e1467291cf8ca140d803af41a03894fa00b34bbc,
    0x5593989d0e31e015ba7d273c1fedc7b5d24909f3c5b74ddf9ead88911e7c08e2534e9cba95d770dcef3fe4a754622f5fee7835cdbccdca70d5797949be7ba91947ec091024f8cd7ee01823519895c8c446ecbcb8521fa16af9b9394ee012c7dce3db349c69d6c705aa7723044b3e8b8de2c31171ce,
    0x2fa47cea1bc653338c3736242b9eb7ab82712d7237af3cec72ceac0d39f476e9f10c07d9999a88a0d1fa2e6bf77172a8f8b928015ef0cc4e25abdd4fa2e4b0ca1884f046025fb3777164061db1f818ae629d45a5a0ac7c769987b7974c709af102159cc9eec57ae0474580dfbdbf290d6588bc54d9dab53d00d2d4563126a,
    0x6241da4a1293e475684fbc8a7bb15307e613e00fc3273389c989cf48e555bf32c6ef9cc6a3d7dba07cff9a2b277f9476e7e5549c2082033e257131b39dd21d4295459d0bd1b6bfc7689777a38fd9edd8ce7e25f4d1b4fb3b6fa531e62c37da2a4d8a6f0e2be97e64ccc42c8a9478e4ccac4733da800734a670be98543e99c8f8df2d78,
    0xb4b5b1faf6fcbda819b4cc9d2ecf52debc6686ff10a24932f43dfe0411ee1bc6ab7d7968033902b48b4841de180468e8817e9c750355ff205c4df25cd29128e52c235b6a012305a3b5f47c4a8be3ecbc03abbd565a244f34d676e319779d4ce724b7b16a766be5a164ab506623414276acf364576dba4ddc22757d3ed288490bddce506622cd66e,
    0x9238f796b6c39030d7a1561fe851d88ae79784a0ca825ae0bc0317dda212ce6e351b00ceadf67fa2ad1c5c255b2298d20924c83be10ace805ef911659a6414241a3625826a4a76577de24c5851618966133f79bab943f76e5ccee3eeb9ac5f878e16ca] (by decide +kernel),
   curved gateData127.1 gateData127.2 [0x786cfa8e4842f9d4eb72edde188489953cffa7aab6c87192a600cd9f190ba27d43b04925e801589eb113dd73ccf6c1f50a603da05f2c636de2dd962b5006478b59fde2e22e892a954fab7a53544b4980c5e6841ee5eee81de2ab0efd52f36616d6e3b11ee290b3a533c8d4cee,
    0x77a2fa14374129381905f741e9e667e9a83d358f1d09a5a29ed4526ed2e36f84dd1990a7f9bcc88db4b72e6cd492bd80d7e3ed73c8183e8eb5b3a2ebef80f43878505b257c9abac096d42ea9d8077995302c5359f4d7fd1e212ec904500091078773dd429c25bb559af6fdc1a75a1d9bae2f318814,
    0x285d3fddda8e7ed0495dcfdb9a6410aaf7a322d2120846f81f92c398e5c02bb81645d6f6e803a998eb85bb796b69be0049f5f5dc29027da41ad757853d9693125806262e6e78b02776cc03a62ecdb70ac54f0953fe3d6fd8a035d8cae6274a6b9bc0e30e5a6029f485a955362c280d8efd9158b90da7ac775816,
    0x9178b531b60b132f85dc0a7171697eec83d6a914676c303b5dcdac666774abfd3ec0391da068cdba0ae4b0a0e068dc3484fb35a15d2eefc75b7a8cb9da8e0685cd016fd657e1bb097922515fe9a1af52cb86ddef311ca83c3457f7388bcf8fc64932e6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch123:TileBundle
    (Certified 50 58 (cell 100000005120768))
    (Certified 50 58 (cell 100000010241024))
    (Certified 50 58 (cell 100000020482048))
    (Certified 50 58 (cell 155008001280000)) :=
  ⟨curved gateData127.1 gateData127.2 [0x98998a0f67e1196b060a1cdb225f6583532f32effbb3a51217c035357c59004129c94a679c1215e56348bf3bafcb103629f4d118f4c087bd366efc99b25e3d1124b39ae4b1029c4ea34970d2407a456d5a683cc74b1ee0a06bd3acee3fc22fdb9e7026af4aaefa8cc20086c2d679a65fd6,
    0xf86ad3b8ef656f182c8e1b64de70abe48988322f356c98e33aabc5123043e881f08f1150634d2835b55356e5f60d227bcf69cdcb1a93bdf8521dca0790904726c542d0c97179da44cecadb5a4c1d3c4a658e56f16da59ca3a56d83fa43b8341540ed1ff908e40f706176b5f1bebb020c4c3a7cf84a2,
    0xbbc9678572d0cdfd621ede5f085dd1f81c6e068d67a92b5bb9861ac65016de4167ca125cce44a3e0117c4be30e9d034dfdef28afcfaad7d842d7037a7cc622f68f949e5fa4412a232bcce51009d40e163e71eb99d93723ee9be08c4ac883fe514139a3c13004b274e8fe4d848c7eec01b326d3b1a3a8b4e59aa,
    0x2b51569f1003eb03ab47aba41c24fe7f192dab2fbc36bd766302f24cf9d4982ba3b3d238a512ea83be880f67554b61a25de47f9c687bb861efedd7c2b4df3c8e3995f38d008f1a0eef96692a34bcaca319fee6ddd7efdc86ec94096e43e0666f2ddb05ce7ee52f21f1d9c64f758d6c7ba0b64b48f093921adf328f46ee770,
    0x3aee1eea62fac16018dfc2b72e7d316372b610eb27db93b78a24b670e9a909ad91730c9613373d2a8dcc5b1deb0a0ee816879f2ac93a9406e8ca7bbecab3d91c06d2fc45336aab9d1e4c4702216c934c03e53c61e9dcca7e13d2f008c1e02] (by decide +kernel),
   curved gateData127.1 gateData127.2 [0x894ab25e6b538cec4a749c1e51de31cef8d6dd81cc3f89de152f26bbda09ed8d0efa369d1c74723f7d348a155d949adc73447b726b8579bd8776ea3c8c7bf64365ebb233f5c44f5e3f2c78e4c956d690a97cf9b2a29627e53dbb128cb5dfea6edf82adbd727c2ebf4fe6fa42db3ed67ef2,
    0xe2e7caa98c89e16a59698eebd56655a918a06875b10481710ccf5747a919dee698b8e35eff1bebe3d5dab58345130d7e98e00c61110c16a7535a3cdc9e78ffc84a7920549042947aa5b4b9467d6dcb02c70879dd4995d494ee9da4dc4ca6739c2991676eeeaf1cee9ea81171d37f3adf843dcdadb5a,
    0x1019b96325dcd393b4f3642585a9c7792735cd69b0eb384be4d2c0f5446a91b5f0e1f0cfdfa341dfbb16e5fb9917863254ea19520da51d2b132a7c85c785716eb79b4222da7832d4b3ef5aa6b84599379c22174f0e8e5a86d78db37808d2285e98cd182122a44be58b5ca03bd399b7262099dc367d86,
    0x7e3aa035a62ec539f3a7df0b5e466a1c4d8d58c4d3a7d761349cd69ed59434610ff12bc49d933079bb53a6b835997fe67569ff9bf07e7d0919ae7b33051459db0295eda0d9c6927aa28ac624d0fcfe0187921e4b82] (by decide +kernel),
   curved gateData127.1 gateData127.2 [0x40c7eccd8c8a9d1d483446dcbcfe5e4078fe984392aa61246bb63fed38aa0b98a96d9c06cbf594ec53a2799ae56fcff1003809a713bb185d581daebd141c617b7514852335e2fc27f9dc32813cc3b4f8a21bcabde7e8786ac269fe3b93c87d72dc4f33b35522f0cc,
    0x524fa4ed026a8bde35ed06083119bec5cca0041c5e7e5a07260cdfd43c1f6e2404bfd706cb72c008458a86149711b89c93d2435c26] (by decide +kernel),
   curved gateData128.1 gateData128.2 [0x11aa0959e58004f4deae1fe243e4cafb411e1f9537bc1391bad6adeaae568ee6956f2ffde9111009c256f7ca5d1b620f109248ea691b7049c2c99330f58026f84757db8c10df28f07817f635704ecabb6555f,
    0x4701b44ffaca142b3d0ab2e5ef9cd866ae03f148baa81a7ee3c3e9a0d4739130f7dd7974cb97a01539f363ed5e12eb93441301aa36b677d6bd286f5c87561be7d2a09fd28fc462844071b8b1a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch124:TileBundle
    (Certified 50 58 (cell 155008002560256))
    (Certified 50 58 (cell 210012402560000))
    (Certified 50 58 (cell 210008005120512))
    (Certified 50 58 (cell 320016805120000)) :=
  ⟨curved gateData128.1 gateData128.2 [0x716c3e86dc4aae23f740fecfdb789e99d5bac85a071a32b6e98417b4d87060ce0f11f102b05c23ecc7c3bccea6179d82616befb9176ad83dd3a222eff99e00a6186a7a7f7a17ff6bc0936c10e73e92358e5b8fdd6f4bd055c31eb55cc867b02baae48f19147e61e,
    0x5a731ef8a2f467fb41e665d8a06fcb394544154dbd3ddf56be64156aca77fee25b4ba0d24bca9f1e79b1beb3f9ca6673a8cc5015dbc969234d364c1b9dabaa89eb36855b80e272a7dcf460d11e6c1bc8bce1d50ba7fdafae2bf2c8c6dd8629b69b0f9cb23de30cd03b76565bd97,
    0x1e5dcb2a564bec602a34949d810daa325a6fd6e9509c40cc6d097c6a765dfa74a1d411e72d7f42fde3537366f659f18ca9d93ba1ae14faa88718b72971a31bacd2a9fb83b6dc59ae84bcef1ce] (by decide +kernel),
   curved gateData129.1 gateData129.2 [0x789966456ec36127c22c3f4ee4a661df7b5d91a7d2cc49273f98965202af41451039e3e5e2bb082662cf79b856d1e22da1a41c9db63154cfd31c6c1700e93706b106dba684d382ad56d2b9cc3092a6cd5dfe17ae93ef254c6eed2f4fbbc5d8740cd3731340667cc,
    0x465e1e6db0686d790541d6666667991b802d3e7c020f293be6016c5944324f06b62b0f27ba9ac945685b7321cde86d7f23ad603975316fdae768f366d034738e496e425d16eff8e1f7b531b53527da24e9857d84fa5b308625430b4e091bfaa62c8d0075fca8f91a45,
    0x31e57b70f51419ddef251bdee41f48410c2a1e58abe3e76e6cdf7b4873354787bd5410f89934f8990cb1f61422bb5b8ea1ad707078633dcf00a67b77493df674e40d15e9b33fda26b5f2c355e] (by decide +kernel),
   curved gateData129.1 gateData129.2 [0x9af6ad1a37262453c6d61c1fe24ed10ecaec4c21dc9ec0e7bbfee392ae3f505eb7f864ac6ace81c2495c7aa05bb7186ff55ef374e4b76054b5f9e337e2fbc7bc921103b9d9c7dfd42690a31ea0c972fe870a4ab355076fe22ff6bc7c98922a41294ff13ee3f18cb51d84730627f9f6c47a,
    0xfe9f1c95fa48bbd6ee1d582ca2bce0b461350dbc4cf7f0b3fcdf1c83ccf6733aa6834f2604cee5cc85219fe4e2f203bf5425b4776f26a3d26dcd2c50f454108e15ddd05baafff0b628113f5e5faf66a2894452cd6c3b31f719f31b8e5a1da1a5f7aa583581e97e341f969cb0f3ee2c2089e0f3e4d64,
    0x160f761c8fdc919007aaf13e5c9c030a710d3c2a6cf424cbd9013cad7ebf25c241d779adc525bf981197e4ec6126e396b7706f0a5a495c41a1f2874e4c6d1f1c13319f554ae8aefb21a6eead0dbd659075f9529469d02ef93cc4f3ec2c6c0545c3f0adf4957f9d3fd50de7d048255e1d40c4048a98ccc89d0b22,
    0x884d478b75086a9715771fc7559129f4abd26506091fdb9d8534f0f16ebf90eb04796f74201f6f35f8e267e09d9cebc002c7b2fe06d26b29194165c69e195ec5b0c2a6ad2f4382a78b121e7a530f9325953ff3f01013f2af7f77035e0276fa3632fb4f2d0d00ffd0b1099dbc11215b6a0359280180461,
    0x23a17e38f7ef0b4504b453b1f4c4c9b50bea4fb5bfb771c4b972001394f827f19c6bf5246f0642d46f8dc4e09b2a50d3da6697cc08dbe388853895f910ab38556701fdeb2f717a0bdc9499e48aba79291a] (by decide +kernel),
   curved gateData130.1 gateData130.2 [0x2fddcc320f01d8a6f1f563750d80664e4ff4165877c09179b48565f52f071ccda9bd7aa0321fb9b358ca8a6f38490b87d2c2cebbd98ff08a7d9cdcfb613696372a35315a6bdbf2c4d05500b35d83860e5b94cd5c4b0a1b795730d44cdcaaf8febbeef123aab322f7bc8cc94a8a0efae9ef639bf84e74a48278ff6a5060089f81a105100,
    0x7894981d50624b3f638257e35ce79fa82ae215ed41bca387be8e9de3f327819803f0bce89cf6009d0a832b2906b9f3aa7070122b15d7d80bc2d894ba16933ea6a209481bf8ec3b783a4c49fbc925bd53fdf759f9c8675a74c28db84c1502628e40b2c14aeb516fb561abef9a9eac745980c723cf52f967d14cd5f70a0debd470e5c92,
    0x47b9eca2cef0eea65efd7065b0c7a93ac7d8427d5741d566bab3a93ef33f9e023266242df543ed26ad2e92a8d26d04b1bdf7084fddd97a1fcb764687920c893285ea6aead2d2fea42e3991f68daa4c364844cd41ceccb868c4bc04e9c8d8f09ef88ea45d091c6342c7bf99d8f36b8953f4b112c084409b1ab437e15a42a13199b8c57a,
    0xd296c3481c64f3ddbc5e1bffb533642bb85064cb0ae0b46e32437777e01c3c47986be380f8f66b4c4c424605246cb4ee1e763cab120bd4e1cf5276bfb4c81eb7bffe4f2da0f99453a0236e87b8ba36d21289a075c5797bd4c023c4e44b7abc718db6eeef1c3c682bc2cfb8bdd47dec6d403c2cb313e41,
    0x2cd1b4f45f3333373fce1eb44e429c23fb9946800cbf5f8c3e06963c994a2ed2a018a84e6f99e96a40f4db3a242af405a9be964502d33f5efb25ead272bc88dfa582235b66e1e8e2dc33e467e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch125:TileBundle
    (Certified 50 58 (cell 320008010241024))
    (Certified 50 58 (cell 320008020482048))
    (Certified 50 58 (cell 500025605120000))
    (Certified 50 58 (cell 680040005120000)) :=
  ⟨curved gateData130.1 gateData130.2 [0x12a0aa71e9a03a29f01069d96659d0f1fb998441bd54980d825a24c1a55153f9dfca084035976c1469e0fdf1ce8e96a3b765269dc0e8e968842edfbe8dbc7223259de3368dba76760d9374bc4a175f077720fb9b9eac7984b07f703e149640d1254b693d09a44ef6f587fb59be4b17e06924cac01bcde81c98cd4,
    0x1ed7716d4ff3e6f8fc04133a149d4736b4d9abb94c48b00d0f18211a4608856b4c41605fbcacd43d634ee642a4185585ad2537d40b7d8f312b43b3ce352f788b8f37c744c1aa21a2b559183c3339ca3d8f5d136de9c4c3423d9ad631723f7248cd317c1d0ee7d39e11be608ae8c6ab5b5967c7aa4368385ed06bbc7f3b9638,
    0x17d0d74c3eec822efc61d3c910b9b98dd4590f555ecfd0a34f66b93e97115598cc7a785d5b8cc6f326f1961701254b97d65d1654362959f8f3a9de397706422d3957ae1fd5efd0717d4445fbfe83a624b17432e328c7c2c3863dbb7232f5860888bf9538f961ab52e1a140e9531f50e357dd785a6befdd6a9e8e2,
    0xfa34a782f34aefb4604d9f6cbd5362b74ca0f902f42a92a315943114dc6ce248aa5b2ffe77ed6358aaa422d2b07101b12c38dd5d4a4e6dae3e4d0b35dedb4f0d5768e23e85392e064a1fd7f14e50d3e58e9b587967aed7c62d1a9210ac9f546abf97c3cbef2c7c3d7ef8481b167093f1e92a4805f6,
    0x16d5f669fc472114816ef7fc671581789fa6ef3860663d46b5aafcfdfed255d2095d83d820eabdbce1a47935be46b2c99c1391c297007db3bac87510d542af36089408939713a05bf4145efd2f34c98f9a] (by decide +kernel),
   curved gateData130.1 gateData130.2 [0x5f2de21fb6fedf132e2fe15688369336bd96402926997d273d965e269d4e6224210fab498cf5da18d964ef0cfca3ffe968ebaab01058a16211dd4e8191f39268e005d12aede769d403437b88a6516330d2bde66917b5e73ea7dad6c4095a184a3e08daa5c6e0e8516ec6e9152,
    0x2bb7e20af40b3fc990c78b4215aa720b863b58202a385de2aa7fb1edf4609374ed9787f5e137d0e03b7f4c15b134b2c1d896ac7a0c3a61347db0f278062] (by decide +kernel),
   curved gateData131.1 gateData131.2 [0x202b6798f311a1bbdc44e5ceba6bf376f2a8a846f0c19ca7d5d2f1f12709d6b291b8730269d466068a331626901c1c1586d72adb274790876a5096a1c9cafda5aa97a60a71528864c715552f9b24de628341466784bacf00e41f7a72b0f9b7ffed76ef73bf386313a2733261ab238859c835a660a7e216611bf031832ba2ca,
    0x31af88662d0d1d621a449af089b425ab67dd300d6cd7ff8f6ce67058c0f7eaca0d84518728404f327589f4ae9f7de64415d23202e4800d51905baae6e079ee6c977135be3df5def8324833f55e6c8ef6e4ad11d3bdb842b9b6dc19c9a8982c782bb3b2538c7a569b7f31d5b853b09e3d7cc2d64f422b3167fe993cad3841a8e924cbd3c,
    0xa2cb9db5b80a131469b41695a17ac05e50cde095c8f454fad0e8fa85cc15b1372f275e494e048a14929fa56bcd9254b50d16cbd27291a25dca2b4f948f791838bbcd50c4d31db0efb1aa448278ca666578d53acd383e2b830312eaa8ed752bf5d8a940f538030b2b0cf22a004dd8b493eba983963426bdc5ca79918c4847e4ce63f32,
    0x2594ae3edeb63097494bc25bf9079f003c7786a5ec6b283e0d61b4dcfe5526b1abc31b166866158693f4af03a8f993bf3958610165a8a3d3b51aa2764418941ffbd234dfc3770436a6f02ace747d58bc11d563d8f4ceabbfb0bd6ec67cd812b4cb1a8fd9a8c21f3056f9dadf55dabd3ff913f1bf20a528e7010d62f5fbc42,
    0xb1033908d7d57a1fb71e501d27ab9ee58731a438b0ba96bd572215cb4a86611e930516874c4aa25d451aca4aebe0edae8addd4cc41e81bdcf6e0cc27535d7c24e7b2e1a73cb92a1047e546ddaff48a8ebc574b7bc0bf6d6c446f82dd5790c655204ddf9fea7efc758612353962a0dd401477bed001473,
    0x3ff96e0131aac36fcb02b2f2e4d77838e787ed8e77e7407eaa6a8275aa1c9fa927b8f5e80db8ab18574fbbf7355e61be17eaf299e0b75f10187ce93a18faee1cc4c2fac4c677969c3ee35d5b7dbd673022] (by decide +kernel),
   curved gateData132.1 gateData132.2 [0x3161b4ce22536f8145d68e1b87f555370b79201f7d18d9f7d02688e6ad08b65c5d71f7f94542c806d8ca81d74c3f5f46ada2e5a8b577d16f31904406088b3ae1a4a227ed5754e4c702e8a256097350121612d19051b0929502084bf2610c7a41fd0bda9ee1aa8b0d2c94bc9ad0fff6bc5cfcb39aa48fd646b88bdb40bf6daf74b8019de,
    0x86aa94c87ee637337632d465e20005da17d31b4ddff2b298301e6676658fc4de766bbff6f37f6af6c9010d5ebda2b2c3ac9eea35a01bfa70b3a136c77b631f589fbcc4b312905d27935a2a5bac90b75a20ca075e4a2bc07ef96cf224de31ee6cd85918d76b592f298acaaca1c1da19da1dc8caf656d392eeb2229f2f2f16bccfd2e0,
    0x12ae0211b3dba264108c0f3d6bf239d052b8977806ecb96817b170a4fcfeadd8ee8520a13a8a6eaf4812237c6a11d1d7e13ceee69c9fa57a9f9f97153de5e776c016045deb80272e0aad371b328fc45edaf955eefa3fb7a080036977d69402016186c511d08df220dd89986f4c60c5a4787919ce8be0fbe6504e,
    0x2b5c6c4da84b6674bd43c8574ef5738f5981c0ad97a9da877df3d87e8f81259423fa4d5cec4caaa02a1d77ab50cd56b362e0add6be69fd08a821057ede0c2fc91f10b35fe203ab5baeb95040dcf6860242a510e451595436563591dfe3a24f4042c3b8201] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch126:TileBundle
    (Certified 50 58 (cell 500025610241024))
    (Certified 50 58 (cell 680040010241024))
    (Certified 50 58 (cell 680025620482048))
    (Certified 50 58 (cell 980054405120000)) :=
  ⟨curved gateData131.1 gateData131.2 [0x2b3ac6fe7ac4681987be66674d9322d078fd9d0a356141bcc952ea42dbce76029dc9d88315f30eddf57e45ea334a76fcef59d04a6854755af1b4bc16445c144ee1935747c46785fc21da791a469c2550b2adfcaf3a9978d0f2303c623ca1ccf5d61c10fad23cdc244b81677b33ecf3924a8250ba59cf19cf6026991db6c5f0b46c3e224,
    0x62ab8fbfca393097399c14af7155b0bb521ea71ce962a0fa2b1e04a12b29ddbbf3f48ffbe036a971c4a10b8d72944f88411cb43ca5d039ceaf317f52b7a20e26ca353916ee74df41070521e28e3fa76658eb3738bd700b9dcdc71ecea817c0d62e5e16d47a00ace030fdd88867485cafe3f7e9d5a1f662523fa33e1df10c4b4e9eddf628cbf10542efd62f968,
    0x21165cd3978decedacce8a260446e1b8dbb349f7f2ae7e93f5532cf3493f22228de44442d938c8e357ef12a501f59dbf95cb8beca96ce3ace33a2151964b5456f3a4be0aab63cf3e4c8ad03e87eda9377632cd1c006122e81359b7ae265f8f33ef9d0b17bddcb83603f627d526f15962fed37d242d6edc851a55c05e6afeb8,
    0x11a4cd2cdabea9be484f7c019e6231caabce1c012b79cdef515be44d0763afd0be8c5a89cfb2914bcf7cea43974ecd55b91595d3ea66463b886aa728eb5b8da744d7bad25a1c8412c498e4c51e4608835799638c7b05af6760307c68202023f97e4df11cc8cb578a678bb87f8f68be9f9c08e995c2988b6a1c32,
    0xda35b1f287ae94cf79b980567d5d6a02da2ea91d85158948549cb58c4bef9b05cfa7c1646c0ba014b07a7a5233d569b895931459381bc0faf1e324b3f379135434cfc43e150cea2] (by decide +kernel),
   curved gateData132.1 gateData132.2 [0x29d5e6f7db491f216eff8cfec3e168aef5f8d8f1d83f20b1d6f0d91590720a60dc32a2e7aff5edbdb552faeeca7894f1cf43b3be0bfde0b41df6e8de89afb3573660886382ca17adcf3fbe2a92aa25d2937e7856e03d2f9d3e006a0eb643b9665c2dd79f4c2b2c2a9e231fc96a3f42c0dcd07dc0266d13c15ffea4212395b801da056b4110e31b522f5d5136891a10d483ea3753f199a52a30f604adc645aaef1a038b0,
    0x3161ddbb46f0fe3a022f76f410b1862b5fa7d2f03fea1a53d77324d422fb8849954bd4916c449fbdfd03084d6f665538f9b541c939c32f9b585bf1ca1a81d5f960b38eec6c253e9a65e7409b03612daae3ce3e7d0033b93426f198094665eb67e7716b6e13c5bd309838321337af291aae62fa05330a84007d08f51a960f14646b87c10,
    0x1c9ba4c6d52cfb99e22ff2a3921b93fb9c161de98f91ce56d21d1045487549a87ba325aa2f2e405e7db6f5b023a6c7d59a1a7b9028b84288c28bfa2574b86b1642b84b7d483b3781b3b89129b35c8b53395bc6dc5182e0119f43668edd3f88cff81cb6d4b43804b25536517965d679700ff1,
    0x9e02809a8dda0ee8e7310ab8d0751a296abba444d09cf7e33bb9c8416df673bfa9d1aed7dbc169fdc648ae8c6a2edb4d4144b634ec5e896b89a9a08d94852e23577076] (by decide +kernel),
   curved gateData132.1 gateData132.2 [0xcd207e4a126c74f3a6d3a12e523b12f059b706e9d3d5c887135e38676e14013cc1d94bdcba2a8b990a2defbd04e88bed0841605d950bbbfb67c8595d14a2633a716ac93ee91520a43edd161d96611ccdf17565428e37286c78349b6461f6c465813736498ecb1482d9acf5a17adccaae6a9948d7c6c,
    0x36984b91c34dd156a1685ac8f9b032508656649d8ca3e686b853e299a906458dc4c9343f75b9ba740dd74162a985fa56a7fbcbf31bf02d3c7755904c59497fa29ca3f68d098b987d60a4149fc0f25b8230d3042264a2c6a6f96703fa29d2b512129903e] (by decide +kernel),
   curved gateData133.1 gateData133.2 [0x21582b637ac7409891a953dc1b3a532722fb2c3bd2fd46317b9812e33df8fea148f0fd135c32a91ce2ffba6de0fbcb2fb0b334783deef708eb3fd1b8a41409ae213be3722fe649a0496bd3c84d75b86a1644e53d1914f43c94649db29bf971576bf8567282d47b55dd95f83dcb52866bb9db18529ad637a9dfe94e9b61c596,
    0xd82ce7825fbc51aa87654863cd3105ee3e333125fe9b96925f3248b843ee21dc4554bea9e378a6719758b933efcc63f1684dc765b1e184cc577c39e42e98d501b2c57dd7804e7ddb5d4a853bb1d3eea70f472f68b4c803fff59ccf23784a6cae1cca0841c5580b995cf2f7e62a1dabf8e541a9dc2b2d8ff6dbc,
    0x1a1c628cc2a29b6b5ace8293f73a6377487d4313cef3c123f6c00af3e6d2bc199fb4a45c302d16587a238d02123e0d7c95942cd0044315bfb69a541058542875c19eec0c660c5c5d249530a620b427f72af4f435610d5d7385ce5d1] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch127:TileBundle
    (Certified 50 58 (cell 980054410241024))
    (Certified 50 58 (cell 1280078410240000))
    (Certified 50 58 (cell 1280054420482048))
    (Certified 50 58 (cell 2000102410240000)) :=
  ⟨curved gateData133.1 gateData133.2 [0x2f10b7a79711d50e1548bd22e5754c6202c16102f924408177dd436180c7856ad668af51c993277780741e7f8e821cfeca05ada612110c265b06c4134d1db73519c82496be35031a5cad19236d2ac41a3b47ad18bb7568e23d9fb590db62730df02384d15964b26d5d8d1c62b2c761aaa00aaed03f1b78956871457a52634e2eec0fc0e,
    0x10087a04f7fbf01994b60804d8e03bf882ce6b04e6d8129a49a6326d219bd8b5bf14d14aae66fb1f7bdedeb4b15c28a0d9720f9cb7a83564cd3c68b8d3c488a1f07b575883863ecf93e5b32ba3af670eab37d802eb0840966a98aaafdafc9854ee7301040c2a795b85a6f70ffd6e4261a57ea59e151c,
    0x1019472a9211d0df6dc38b5910d86d624141cf56b426687a34d10ce5b22e9d9606d227e797ffdc1f8ae7093a1c0e567c7e29196de9d1ff9b9ac0c0ee360b4dc9c471d4a93b22d32e] (by decide +kernel),
   curved gateData134.1 gateData134.2 [0x17e1eb8601bb7a7ab7eed0cc82667691c095ec50bdcd75f9694567ca42b60b2a1c16006d1703f2c5e3062b5a479e2e8ec2302c8ac99c2e5d0129a5dfdd247f616f8c05b6101a57056f774a4deb8d8384015f46721c4148204913e8f4d9c890fad16ba609a2566bae85a71308647e70284f216df705f5c8e2b10f4,
    0x1ab9235f30abf7934b4be7627b49ead2ba97479e7c1a8e9480771a6aa33ad14f73767827992a78f85731c68a758d5d385d5b50bb2b5f413cf552ac45603814f1e837dfe7c4d97c79bf029dad4a0e19f69063c0ba60ea25c5d28558fb6dcf2e5d281e07375] (by decide +kernel),
   curved gateData134.1 gateData134.2 [0xd15161f53eab116157b21ad7a561b726a2377c9827f5c15ad5fc05aa79078f1b7eccbdb1a0f76cb6aaf3756c9d15d84cc8cac6b52dc16236a7d69b691eca3ee80b71eb224003115437f52521c3528381c62a282d7cb1c1dac25ed89d7b4ef2f345b34d5d8f80731e3fa4c634b67c174485b48d61b58,
    0x1fa2488b2cda3fc4c79382682c44a59e0bc4d292a4c2dbe395fe908da5b40df364ea2efbf67c4c35aa525f707535c993db401b2b87381ce875df5abfdfa49f3103bfdcfec6e983aab10f3ad4698f2d9474dadab1ca7a7] (by decide +kernel),
   curved gateData135.1 gateData135.2 [0x2ee7e35ac895586fbc38ced727c7e5a388283861feac3f1bad556e44f6ebc6d6ce1b23225d62f3bcfb95312ff28f411078edf6f209bb36e67efae3df324f3a0fa63af112b2c334ee43d81accb25945d048c7b091af8d10a07313d61b2a6ebb2ee7fd82474d29f227c35c6ad486606074ea5e03c4f9c7ac690eab71f19139200a0cc8028,
    0x22447428ecb05996eb5e252ac818214d47bdbdfa164afc997924efcf8b905eff4d6ca705d620070f4722a7be1560ba968ad75eab50bb292d3446262cc7c04f67a96e434903e77a6376ef18f24ac0e1aeacee3ed2e5a4e857aeaac7244401aca83ad373ac9f0b77f6fcb75458c6de724c2f511b8b03f5a6d3a,
    0x70f54dd65fd9485ba8285fb96e90700a054a4a35eb32b8bd3545c32a582599b0a8ae2641d37abc1903fd60057e9bd9b80be9745273f903c6c858e629344e03414403d6231f117de549d1f73c2366ab51113d] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch128:TileBundle
    (Certified 50 58 (cell 2000102420482048))
    (Certified 50 58 (cell 2500160020480000))
    (Certified 50 58 (cell 3000200020480000))
    (Certified 50 58 (cell 3840240020480000)) :=
  ⟨curved gateData135.1 gateData135.2 [0x941d957199f7ce12a2f207144542859d5c6eae1f3000e6f718d28dfa635ac96a107ba1c448c9beba4a589d6709e9aa4e8fed34397b83b0e0ead400b792e577ae2705e5825ae19831862273cfab0f095921ed6960a944b33acfa7588c5442a3db] (by decide +kernel),
   curved 0xaa4e5a7001541ba9cc1b19ba5d2be54ca5d5a299390a3c9d7311e3485e84baa9b80f6cbe2f5254b2a7f1bbf19078db2c16a92f6706d6846c 0x10c5ef2a4012afbdce2bf58071 [0x90ca3c9b4900518ae1d6ae2fac2dacd36863c35695f3f93bb4c5266587a51a223af6a513911994560106393db379a0d38aa5bfd9f79cb8ed8a74951ad0dbb36430cb1cbc945f0648be86052220969528c65703def565d4fc3d8c06c0c97979dd] (by decide +kernel),
   curved 0xb152724949a5426efc90e79f068c48aa5496b5bf450b0d51066b34bf927df3299bfe4b11d41c89eba49519868c2f0af2b6958c53e3b70384 0x117fb4c6fd8976b661df4c0bb0 [0x88a0e7c07a3f3aa2a5ade6d6356342e0dbf13ae840a20d857e4770d5106af15b45278616707565027c4967d807bc5b5f2c03] (by decide +kernel),
   curved 0xbf60fde9634a071eb67438f0b36bd4ddc1ccbc259dd3a44c0328369e8b75e833e5c4e7bb949df2325b6189cbefe9de81fac7867397e41c18 0x12e8f8854742db8b3db46a9af6 [0x7c198bdfc06a499e86d1775b80b9f1b3a74c69e8448f787f24a4e5f913fa6e1a2aaa0c7bd57c5686e17bda380806a924e4457c82805032c78b74e9d] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch129:TileBundle
    (Certified 59 68 (cell 6250000080000))
    (Certified 59 68 (cell 6250000160016))
    (Certified 59 68 (cell 12500500160000))
    (Certified 59 68 (cell 12500000320032)) :=
  ⟨curved gateData136.1 gateData136.2 [0x4ed8ac4a6d78fe339b4b482abedb124cead04f256d813bf3dc42618053860a3474cefb1ad720778bab57660fb0cf6596d80650558432eafad2618c726d0d01f95db411b1e7145f6] (by decide +kernel),
   curved gateData136.1 gateData136.2 [0xc48fabd041afaa47f4670b4a02555a43bb20765dd471490813c1dea2ddf9bd34dbd1b8dbabf2ee639d4f3e0c6d989a2c7136996f18df14de5bc6] (by decide +kernel),
   curved gateData137.1 gateData137.2 [0xc8117c003612559285eb15433c84fd24510ca1681c68c5da9066c1e6d0f2c4eedd497f81e5f07eb9427f9e5b6bf8a5e6f5e2d025b5b5a145838e] (by decide +kernel),
   curved gateData137.1 gateData137.2 [0x173c29ea028689338da3cdda9d5e6119da5fa6cc658c28004dc3023183f44b4d6621c46f6a1f2dce35f85ac7dc63b44e0c7693284bd8611ca4f5c73fdb18de1e57f062] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch130:TileBundle
    (Certified 59 68 (cell 25001000320000))
    (Certified 59 68 (cell 25000000640064))
    (Certified 59 68 (cell 50002000640000))
    (Certified 59 68 (cell 50000001280128)) :=
  ⟨curved gateData138.1 gateData138.2 [0x25aa2b4ba5129620b916b2261177787b42deca6cf60f6f141569bbd65ca89f490867722a3602182266b95bdf61bca4c1f473ba795f4da16c9db4f73f90d6f2ec7835a1fd4359482] (by decide +kernel),
   curved gateData138.1 gateData138.2 [0x194959f7b23b549d46823788377ea446fac302fa815838cd5216b460dee111cf608f0085d08b0f969d96cd120ebd9bd8d38f443833ec72cd476506ab649b17f17b1822e226a8adffce2145e160929747a7163ffe88daef57fee43ef273b94e] (by decide +kernel),
   curved gateData139.1 gateData139.2 [0x690457c1561056c46a20fb18d71b485af0071ce7866ac6b3bc813cb0aea6512ff986f70049487cc0ef38aa3533742f6748ae6508361b9184ab18ac7abe7223d6778a0a6355b203c5c3a3b66a6163060103158091be4d75ad14887b3654871938d40891f144bb32671f35dd0d48d852de122d7e360ef8d325d00379d6956d0e2acbc0c1f2ebe7881d85f0e4e1ee51b66542] (by decide +kernel),
   curved gateData139.1 gateData139.2 [0xa4f887ff811d4c87c991baad5ced2b0e6086a7829c015c3baab9606e92c1c96a8e307b21c189f0d36225ac169615124b8fbe29bf36180c74d28d1d46d6c06066f73b52fefa4bf1c6b047f8bda3b9a6da6c4a84415fa585f68c5738506cb72,
    0x114c38347cbc5cd4fa4e32ebf9a8ad43be9c282e4b7a6575070940218f8efd9c6f3c0ed9bf87fcfe9b0a4427869d10106bfb59443859c0e4ef3ed8c83dd783564f1cdd122ab6b0cd10706f45db3aec22d5c78eadc50093cfc59838c062acfd580558162baf4e445df7012fcdb7f6122dde7292321deeeaec9d13a1bfbefc38045910852,
    0x3b7ad36335a7c5d242656399825543f6f9e6c44454f9ae062c7ab8135725a2d8473e598be854d5b2db50cdb9d59f2c722a17d63d57c595647948d42843e5945533dcb44b28e07be4f96eec30045ffa2912fbd4ef82a2461d5b080232d231dda21fab44954a565aeafd461a0032ec751fe383ad968b91261cccc7b373063f338827e62cf88d75a1d0e9c3c07a852037ef98,
    0x3faedcc54df0d7ddd4aec9288f82e0c8a1b88889645cb7685e8e130c702647832af98e54e672ec6b64033529f80ca0c6b7195990bead6896dd286c3ab4f7ed81aed7a9c2cb7f4d49536c3bbaf7f825f35a5fff52040638b1dffe0a9a523a6434c2af2d5308152c755b72adbcb049c3c84d1963e3a986a32ee01967e31b1850357f4c9846c5f3cd98a19f475f863407cf5e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch131:TileBundle
    (Certified 59 68 (cell 100004000640000))
    (Certified 59 68 (cell 100004001280128))
    (Certified 59 68 (cell 25000001920256))
    (Certified 59 68 (cell 50002001920256)) :=
  ⟨curved gateData140.1 gateData140.2 [0xbdbb4be4c3af030cc84f7f19d20886a4b8ef0a92cc05734a52ca23a159bf6a3c9f174939187e8b51686ff028750e2f92c8c2a389a339f70abe1286ffa9d59adcd4ae1da446f24c23d33e12de95837fd6027e8d1e04e] (by decide +kernel),
   curved gateData140.1 gateData140.2 [0xf6eb00a8bc77fda8a6f19b98105597d8eabef7e5274eb4b97edd73778d5c47a7b5b64b3cc332081a33f33d71827bcc3222c2994c8622ea16aabcfb9cd0bdf36da94273a09e4cb6e6eabe80968a608b6032d9c1ba4dd634604660ab08c5a0d4c5d10a08,
    0xa5135dde0f7adbf750535d1e83577227c1a174577fe33d39a41e797ac0e260ca6c51532ad21e959f7eadd242e22a5c5984999dce5829b5dcf38908fa86535a92abb21ea8015a128c58363ea367d8e85d9c6ff550c756740ae3ae] (by decide +kernel),
   curved gateData138.1 gateData138.2 [0x9bbf3b8a9664a840d38a37dc84c907faca680625c8a0c7f13b34aa0586cd419f75f865f1cb11f6077fa0737376fc2c9065689ea64ffb58c961c3fc42f5de89eff94ae25d4c6ad42e5b5773e32be3521914c10069761002e9ccd0ead7d5f56a9fb0b755ae0f5f16c,
    0xd7eb770c676cc859afc20c29cb00c98c1d0275dffd4db07abef5ce0016dadb7d5ecbd32ef2d5967e5b5936d427a9ea43bbd1301623579b3387dd299c1da2cf9a97c75af120b52c31cc33edfea2775a4526ca0f5c2e0de0ebd0de596133627e0f895fe8ff8d888c0ec8bdfb673add1b721cf8cdd4a1b7d5e6ad87db92910a4a9d73babb5bbb0d9b0,
    0x22ba83333cb015d4188db6cf27a6394346406402435eac1035325d3adbbb215ebfbdc2eaa47dfc56d55183439ab416a275ece9f2d93e7bc06c39a9c959558eeaffeb3034e10020c8039fe8efa0ca0c5af875e35f46bbd8b213948b62578b39e67359c3a2a2c2d9e31140946f52baf7fb6f0b0c7aab18172e56fbdc0fbf743150b4ee42c2182ced6a4fae81f4d0948fcb56,
    0x8de906902ba82540aca6dbdbc23c62d89ce907404eb9d526382eff0e7c5d780fdb9ce01b56b6e1851505e9ca35d254b1bb45c24ac3914f3ae813affe1b39166768a472cf6aa616236a7c3bc9db4f970b29d7a7d8b710097c5c56bc942eb61137bedf443eb6b2b553fbd1d0fd865b80eac929cef086d8f68b52d884382b7f6] (by decide +kernel),
   curved gateData139.1 gateData139.2 [0xfe4e800d0f9ab43bfbad3a915cbc864f65f5101af9b56d8f49e979c5a0a3cb5331c8682388d6e7e90ede29d4c2ca53947f4efede2a2eda41f9976101d75102f1ac15f5d5b060e5e50cdf5409bcb9a3f5f3a93e2a05102a8e4cdb7cad62352acf71b50db0b06a25d2319ebc36,
    0xe7217295c4b548906214d42b738d5b6c0c592da6d5f79c09310b588a423b2a3e8fa7678039e25d229ff0c8a7a8cb42096a45d105731e430d380b38263476a920b55336827b48b559ec2cda6ce92380627239d922eea85e35651007a55b15d36ff7ed9eef320b0316e907da29b52a7cddc7fe3416fb7ae8e2121a4d52f6c7edeb1ad340d403e90ae,
    0x14a76aa06739955fafb782e18023131608b0e563942a71314315063d36e71a5ce680d642a20c9ba0ddda8d795d3007c0c6d13442181b1b5c199645871d53421410058a1a94ab42b7e2007f8eadd69f9ac7f9a0f52725477958c84994b602f06740b737aac4d4d602] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch132:TileBundle
    (Certified 59 68 (cell 50000002560384))
    (Certified 59 68 (cell 100004002560256))
    (Certified 59 68 (cell 50000003840512))
    (Certified 59 68 (cell 100004003840512)) :=
  ⟨curved gateData139.1 gateData139.2 [0x79f8819ec3aa332ef365e6974ff9166812164df6389a57624efadea41865d0a085f97cfce9e368b2391fc4b8dc963d8ea7e6b3b92c199b06071e4d79258e8084b28cf7e47fc30ceb7b4e7dfabfd90588896a9201d61c61c058d940e0ce1a7024eaa454d8320dcfe841503b57182360c58,
    0x62eda773d537b28471042676ceee414ac6f891c597bfbcc299ac23bafe7a13b1bc0a524ae7ce39cdc383e6476732d83bf80af49094efd31283f4d3359d52606fbea0e8e7d735a701e5cfc7ef990d3fd90103f8d9666e82616d69b80b37a7f336fef2c2705cb08c14383ac6eaeb703fd3879ed63194d1462baf01409268c2e5bfc4cc3302c7a04a6,
    0x12dc250e676e519a7cda04740d7380ac3c91b66b5195d487f0e3d01ab047ac1551d24da9ed776e2489b0b65e7c762923b7825aa47c6b3c638d09c63d7ccf295459bca2952d456bcbdf1356486fdd77a98849715465108c0638a46a72f2a0456a6c384bbabbb02a4d4450a0b5578ada13bd553c0ba024886f801018b5506b3fe7264fbf6ade89209c4809c5d230c153af38,
    0x229b49988de5e169b4bebfd694499f8ad0aff6739fb5ede5bd9d57c89c4f5e2efc561d15c00c345ea618900455356681536221187aef0d549ada3942084a094151fae6b2938a5dc1d32710b74c7cff1768a30234214f7416d1e72d9b3b063ac0624d55f026a21b0956429106ca4d81395f9baa41cc49c17dbbd571ac14a00026877a21854ca33144e9e4ff56c192c4301bb5771e160,
    0x38bff074ff1a71f32f81927eb80e4f3580e40a5efdc5a4d7e214bec4d938b4d483ccd56850e6c01d398609cb44460269211dc784b7d288f9027a1bbc9442a48e276b0b2766758a1f8bb0435e0c35937e39ba3fc039f56889ab49b10020b1908fa9c65209207f9c7c77f11d4252c69622c441b60241e5c7f6c78c5a1500cad7069a5e74d92e78c176df06b231528bd038796fece8c96f4d15d3f6,
    0x83dffa187a031fc5ab693c7aeb7f390ae75cd7d591013781e4697c818cebade720c22782520620c9c18e7180a45c3df455d807689852f4d93ddcdd257e9c0849239874f8b7729fa25d112e9880bb13699e2704147a396114ea4d59c9be3f7ead4e48044e23fb3c13951128b8d463c19f4e194116b291211baaef9f537966ae992a3d568c7e48aedd4b67c1f184dc81948e062459537ebc08eca783d1b72d9e2a78d388,
    0x1315884c55f3b02f4eb31eb4d5d5ec58b9b25d217cd6f98d879e182e968012c3d00f196a54099a0dbb5662a9aab477a0dd6191d38c0ed9f370b4ca60ca67e793956a64b72667e1e6939787de9feae7e1d3a41eb4bf6144ff906cf57ea3cd580c278e085fc888052ba21dcaadbca14c8c65a02146b45237155a6851e77f156856adca3481289a83b2b194bad0e] (by decide +kernel),
   curved gateData140.1 gateData140.2 [0x863cb895054ef8d60b523cf50d6fbbbe8c463e03260bb6e905c0167a60c739cdbde10726092cfea55b3784f73d78216e13210c6f5134e7944c76445216fbbb1bfbba75200b3f5b581b65c123361e827adb6cc716f1a5e6b197dc4bc98a0c8e9414b4e89d161cdd074bfc28e4b3d6a91a0,
    0x4e196db9ff2561e00eea95b6cc95232c2bb0070fafe4adb95a5fd7f2204d61ab6746455925a3aad02c2b0bd2d1ac65bbbfdc826deb5a1280c142a37e0620a2f3b6ac23846aab316d5b2d1551892b35ffd8885fe87172174b4d556f60e13a95e79c26157a5d33d1834ca1395b8e161255ebc0673f1c218d25fa2295f8ad30dd33a76636,
    0x10df49039e285f8f6411cbe30edc49761637a3a18b559e173acee84493e5b60a97ada38b3ba04ecedfece9256c8ba3c1943ee0e521905c1c36eed19c7b26838a6357ed8cec5d1759f620c39b3cc6f1505dea8f1abd6434ec02790d3c087e23a6690b5afebd40f819a688d4ef37325760a30b49c1347d5aac74e287d64412a577e78cb7a800f9fbabb35b77854,
    0x1d30e8f4bf6d0f2c9393b7fdf62271cd493104f55738c1376749390b2bddf1de878a5d6e8153f7f55804f8b7ecca19f81fe714dcf8431c391a4cba86537caeedc08cb59e94df88b0f3f12620da61a9bfc80a74e5a918d6e1fceb94007f552264f663a2fdf47cf96e1feb5fdad368873e507c663d47cb610c82daa866bec92675ff4caf011758069bb51ee121f9d5ffc6d2,
    0xcb3962295ec5b6463c8a42284703428c7dc460f0d40834692a3ade0b9982ef53d290342dc7412a4453b3324aade03f2eb4600ebb54453170ce29b42ccd3a1cdd9d4c056f93019a21076794a4471eabfd967211bf8ea0b26bffde97954f035abe5257d2] (by decide +kernel),
   curved gateData139.1 gateData139.2 [0x2ff94727826ccbe0f79be352aea88dea370abd4bf3beca610285cb78d495c3a6636fc14ae049f25a22ad323a34df9dfa980b56d05db200c93b8054ba81f30014584186706dc48041d8c4f6438181cb4ca2e0cb6ab8e553c3e7d321c870a4bf5d54f59ab70bb152ab2dac37597e96cbd89194762c09f43562c61898acd18d81121e0b6ac,
    0x9cbf9b3594f41897cad5860518c631d4a9444841d7355e6398f7f77e46c9573a66f5b463fb368aa201b563654cd6fe85bfa86e4716298aeb8c0f83c9e07a6a6e7d04461c5dbce7f967fa2f54ddba37aa0f235fb4e53bc8806158e8306226c5f03ce9e35257d620bcf8fd194437f5b2b8369daa960d971308ec17c262ed26f01f96cffea4a18aa01f012764ac2d496d36f4,
    0x7b0b2163a392f0f394feebbd472f6c48353219e961b03d7bc36831f8a0b159b3de676dd65c48def7dab1a8c1afbd571a899a0f9f5f37b4569cccf7971bece55883ff97ce5895e967a233f53aa90133c94b5b1c45c0798fe0972825cbdfe1f98a87e21c690931b03ef9b8837e9d7be74f3c34c366f726bd42c648e7a62491a561b0138027ab976cc4045ea25636ab162a0e47e7b4a0,
    0xcbb8874f28279e1444449605dda078329a6d7db013044b0f051d5baf451eb0b9b9c21e1a2d255e43a2b7956eb86d40e511bc7766f277c91c9ae310da5028cd64b49cb53232205436123afbb3bd56c56c511d0003855a636a7a695f9dfd5a5717d41e56171619a2e94d271dedf7ed219a4a71918298a126ee227c243de9dda9fcde9f7685b4cf2934808692949569fdc95a6d219a90,
    0x1d09b23cc084a489148da679f817da8f479791b4e075a9327190665526d5b69af0a000b0ca974861125d0dbeb6da0bbaea19c949e8ed0bb59a25b7aabb87109371659cfba5e5b2060187d31ed17441a79d8929d1ac474056e915563dab52c6e5012550fb06e351d10963a3ec28a521fee1c55ae241a462ae1af90fccdb2f733f3c8debfc7ccc2e5e8da531a035e412edf653c1e3cd6ed30527c2,
    0xa118a6e60b99575ec99b808b07c4f08f55235b0688c0335fc2c3ccb0efaab743806fa5ad5743b0feb999617380ba8f7f7f26e80115cd1074ea70283b55aef9b9a9216954376ed3f139f945b5f672592f2730f8ee2ed8bf9b982c863a8729e0e990a21bf322eba53a45f82f8e434b86a790ecd4b456b08240099c24cadf0c8f1dad14419c56303daadab2588ba2fac8e8c1e9666663f7cb1ec2281aaa3ad919cb57b06c334053eacbe1595a0c,
    0x17474dc5716e26ceeb06366d8a503c2dabef8554ec27a43e9c9a9dc98bbaee1eccc3053351b3bcd95da29073766499defaa0ff2e88897423131d8588b23773e13b48efd8fb1826e0321d4fb17e9fab5252a28c78573134d0100e3f02b371ff3dc04329ae34a15bcf00d98fb7175456f82bdb5d16a261ce9036d0a61decefb5365a0f46900bcc200c3e10477ce14bef8ec312438f620511267a994dfd2fbf94e00a607ed89aa013fe8397d546b96231537ec5b4d75e6,
    0xfff33cf7bdb33e888f0de8f06c3444cb373c59ddbfba7ffccfa762f3c50c46845c712d6e98bf09dbea2faa5db1926812ab37c66a5adc6324ea121c9de156cd0994c01b391b5fc69d19a1c2f985238ec76a5809e635408ba080a041094257802e8dc1df431bae2eb13dbb58a42187b2d8425abc418706d1749fa25cfcdb07cfe3491a01881f5c5c52a620a361dc6ec072521fcd9937e11d0333cfd4be36b50010712d8ca9de6cf0797318937eaa929d762,
    0x2410f56680eaaa5c8f5d5745e809799517a604a08d3968828a6f817943505f0bf2b06b09a94f6dc93d4b4690f3eff8160026861c7947c3e6c2339435c4071db69c087bd60bbe27ec13e3a33e937097de464745a5c4f9f23b3e849ce908d2ad525a1546865dd86844e603fa5103d9630fb2e213c68b25f431353b23c451c29355539b8d47a7cda6c6064a932e9e98f32f5c8c087e4cef1794d81ac89f7cffe14acb01ffb2b3bec4ce4348ef9d81a34c3773aa52001dad256b6578,
    0x1b548cc1a9f599b2948ea3ebe202206d80edb83bed56506f0620534659dfaf045219b465ca9f05d5b5f6bc4ef7cbacf40610a492b62493149c8fa06a88e61dd360d0ae90b75eacd9f6814a7221dc4c67d806785af4fcbea11546b08ce5731007114e6cb97af4b6dd5e40880f71dbfee76d6093e563130a78a5d3f89a13013f32e30905b03e82260e2a701671c37303948634a2b2eda] (by decide +kernel),
   curved gateData140.1 gateData140.2 [0x15f9a75407c40f080de3d4b74dd40958bf6be3197730cab115d0b3e2f63ab88d6f400665d510f10f5433158b2e21152237a28af92781d904d23bd4af34b0f9dffd75ce53a21709299d9e663fc54f08bf7997067460bec019135f8faaf189b90b50d03bb2e2d44adf74d28e213c4a44d28cb910e47ceab60a927ce,
    0x32615b4c31a3024c510c601bd67700333cf4ffb120d91d5da229253bcccb6c88301f592f1ace2b2499c025e61d086b55886564456a1a095cc820edd4bbb5f12a7df7c3582631c0ae4a6f94550ef2d9f91fda6a9221d9ecba75613093e38ef997a87247765fccb31f5e7ac6f92a6771d9e42c5395bf61a7e1030815cfed0e5a11d9856c0,
    0x230f8310cab5b73ce5d27c522ac8d98656012dbd2685a189e763a15e230b8f62d2765a634aff7f64a2cc7f383a798f7993080cf83b5df0000898b7f656bd40854de2d348204ac92d1b4ec7c4ec1c784fcaed4d3997fd06394570f705f399c5c2ccd7ef0abdf8805e2ab76766f923e77d7ac2d406dcb0df47eea6d81a7ffafa5ed122aa5bde34bb0,
    0x788261e7d5e48c1c147fb23ed07f26ad9d3f39f798395f650adbd6b3d3e0e17343f82f785abb7542b5e74b5d5a8f448a34d174e1a6bd3c75566bd1154d2bf5f2f48e1ed07024fa6f491bcfe78932c95f7d3e6f8b50d950cc9017a490fb28d2889a5b851a3a411295cacaf147b1c286cd62c1566a572564d663b2e4da086c06f28fe70bc9491d7e3a45f1e9d4,
    0xdb334f4b42b0d46aa781df91f8b65090f079adabe482e73cf1c58518f70fbc6c15ebcc2634280b70fe16c601759ca97da7068346756eed7fa72ed30e0b2a21be6f88c7f93ae9077d56da5f0c4a24fbc1b28c986c40729c46b73bc8a10847a43240804e850964af5b953cf196] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch133:TileBundle
    (Certified 59 68 (cell 100000005120768))
    (Certified 59 68 (cell 100000010241024))
    (Certified 59 68 (cell 100000020482048))
    (Certified 59 68 (cell 155008001280000)) :=
  ⟨curved gateData140.1 gateData140.2 [0x596e6d6a417f37a428908663dfa4b23ec0cf40158c9fbab914bd54c573fc871a6c7d7d889101711348ecb1fd8237cdf5deb9dd28442c74588647b3839a7313041ea39ef0ad4d30f3e5ac89e23ffda62377b6f178e974b66ec00e5ac9dc6cd5b55d0fffe6a46169cf50c85198f6f14e692bef65f10919bed357aa8c86f298a20854714d0985ed0475847a6f196,
    0x8b922f5353518922fec41bf8b68737310d883f4f62f3c99d878ef4b9ac6336b3bbd22f9e783dbd5fef6d644c99f6a61b60bed63bd701f4c03963f4cc23ed4112a40e6e430e1f2fddbe78b96f12585d011a78063ccfa72a44d486a0f99b16477b8a3df2c6f2986c2380fa46059f49d898de6f473f6a2920fe1419604fab247107cf3738254fbd029bac44222f32f4642354,
    0x97a2503432f773468fedeb68d0166ca206bd81875f5c5075d5f8f48da3c62e93124ca5923b85631061cf406ae61d2cbdf86c53110cfadbf6f435278f98894f88b8b1d0336b73c4281defde03dc799b42f5c7bcc54a976e15ee68854c5f601c933a608e1e303d0b6c922dc33d6236ef7b83659a38be87b3d15f23b84605bfa587b7973dd77d999d3cd6916be508ee609d9e,
    0x3f5293098820d19c5b6f929834fd636940d7e9211cbcd17412b84df222bbf4848e88104a45798ec21b458dff97a0bf6db20bc6b9775d32c4fbb5440390a66e1e5c8e4acda1e5a565c9e353adf01d4943b231a3e9b57d126ca1f35c58cedf8bc5c0e095b6e1416c694afea0ae7d7b88d042cb192bc88768b0095ce1c19a83a24e81695d44482c3d0219bf0997a780ddca6fd3d25a3e,
    0x9caf7e5539f83fd5a8f6916c5d32d270a6cdcf76b72a4d7219e4fad71bc3204c478191466aa6fa15ad0ce6cc6139142078c23effa03ba0e39f0df29376d747f6afe36eefa7074b7e3745004abcc81dab2e4da25dbabed69050e9e1ffe441462c0d4356a0451fc34a051da68bc340210c8dc3531e7e3444bdc97c9040cbf626cf0641072d371d69ac1d20d6e104b2b199dea62d7d52,
    0xbe872f4c39235f212306423db6a0f7a5811a08ff9ca4d730b0b4ab5c2e9703c6e7d9a5c14c8f2f680a6ed314fa910429c79cb6e63362b54f73301b613ed0d736c63f535cddc46a891cd968f8b06a92b43440105e1b3f8be305d2190f2af7392f5cd6ed3c2e24ad73cbbb5d5e473b41716] (by decide +kernel),
   curved gateData140.1 gateData140.2 [0x17f4dd8d21e04f2b7095307226bac44cb4d136e59f60a64dfdcbf182d68931e422203f74bdf597b75ee9dc3c961b7188675ce9623b56c22e0c04b5ab6324adce9ed5ff8e4831b318404b846d4a3d528d478a9192870959e712cf6f0d2e2e9cb4e64b1d0218e56f390c422214fb34f439fb8661cd97a5aab4ec43eb6d1fb0d0,
    0x286e8a1a91a89bb588de58acf9f53fd42722644e5eed70d538801f88c4fc69fc9c8642b73c7a67baf1f52e384a123f8bb3bd2fdaf6171e0be861d75fee480694d9139797f81b1f49cb7c505ea701dc8d2e3ed45e34e5c81acc43be430ce34d6a9c2828487b8d630d40c7c6b260483eeca0d22f2e068ade2076f50d5146dc4d9b3e8472e,
    0x1e9a15fc2750fed4d7bed8692e9d9a067ff64187b290ddf4cdebc2c407c8474e3bb3abfdde65e0349371c974b41614824b8f8890e798cdb86e536bb251e3c673da183d87327015ec4bbc61ebce7bedad1fe146a7640d4aa8d61f6fa84d27d80466071e024815a95a649fa8af2ea468c6c0c8475c4f9b51ba1bc498268b8e3a,
    0x31449fa1a2768e4cf88e3ac8c4cfee3a230436162d8b5dcd5cec9fba517ad42408d3f33d74360dacfdf1472665a5139059907b51b3cc51ab7f99e1e20b1df6f9f2c1269ae89934286a92a2d107c1eb6280f3c1744515ab387f31b21791ca473b4aa0ef8d216b7a7c632885919b39a830d5c69023828b2d00176af0644d908a18c99d8ec,
    0x282310d39f8f341a67245c71f5b329b6d335aba8e5fd287e7e29e8bc61c12d109c6f11ec107d97ffe9dd800ad5a5d40ca24b8a869db4e1f00769b4125ff4acccb1547381c9ee211fb365bdaffbdfdc59e20661857eab6d8ea9ba32989884f2] (by decide +kernel),
   curved gateData140.1 gateData140.2 [0x7c8cd36732d172531498000ca1bee72f800c93a435be3a82fe2a04a0eb952060910e9fea0ed500d6656643b94c7d0b25a6594edcbab4038d5b5981e368bbb8fcac1701406eea5340cd59ccfd44571dae88125bf18c2e8e8c75d89556901126fd7cb0a5573db767cecbe6ec3bce4b9c2ce4,
    0x1c4f2080ef7406c2bd0d79f0697242a95fbfafb9b8d68e731bc6517ff42fa9e1f58e6f789509b40c94ec60993e423d12edfb7d42fd7521cecf632] (by decide +kernel),
   curved gateData141.1 gateData141.2 [0xfdd108701465b6a3cf1bc7fe362c37d05743ec7a765f12679fe463a9f3a65261c762430eaa93fd1bc280e4b3469f1cc0f34f38a466381b9318abaecefab66c09e7b6af1baa775fe82f2c1673dbb8436e357df6746e6ce90a126fa944288e205320ff9a,
    0x79193e73bb484c8b2791bba32512eaf74be76102a9951a77a4126a5cc5e25d2b8ca7ac11d9a1012aade280a07f19d1b588e13911c9c98d13fac5021c84d3eecef851f710a42e8252c9363c7deb7c189357bb37dbeaa] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch134:TileBundle
    (Certified 59 68 (cell 155008002560256))
    (Certified 59 68 (cell 210012402560000))
    (Certified 59 68 (cell 210008005120512))
    (Certified 59 68 (cell 320016802560000)) :=
  ⟨curved gateData141.1 gateData141.2 [0x92c6368316225e601a817633d4b9a8adc011cc97de9e83f8f851bfc866c7d6ab5dcfdd8174d118cd2da1b31456f38ddfce6584c30f0fca4fdbd5b3180005e9c8fc8a7b0e8cbc78ee4cfaf1a6965ad0902eef094218723c767c3446094a096c8a6b7c31df7715886f3ddd58a96b7025c40,
    0x100a6261a16855b3136a7923c5478e579ab378835e94b9ff0640f30cefa06f75cae11937bfcbd3917a32263c5fb23662d86676f80cb49fa878e05b1ffb17cb51c12c12231c3676c2be134414743d972693d8279246e968d59d30adc492ff291058867151dc8289e69fa547a21e94ea6428822175d80bc206194333d8c8132d43,
    0x4b80324c832581e4f7399254d78735f0a2cafd35b6fbcf6a98076b0765b9aee9d29b2a96f4a7fece64c16b8455214f2710ce092ef79025c5f7896f69509dbe56f0122ed422fb0faa5c802f46dc33de376b1136a7092761682d7edc406f20f166299daf832e77a70a95a9adb24cf4268ff68754cbbd645d71b0ca] (by decide +kernel),
   curved gateData142.1 gateData142.2 [0xa0360cba2409cebb522fef4c21894f76533c834df9aa59e369f62cb7551a42ed9c367cb107c00c0aacaaf06644927be49f1d8c661707e0b7dd1c93002bad15a4cee9a0253064487ec8a38c38fb4958ebadf4f16ee8ce15566c7040a965ec748920f2a01ea2a0ea2c563011d51de690e02,
    0x8ca9d259a19fbfd52da07efaf81362b95a009291b44aa38601df06f73ae4954f255cda0dbe30b8ad68e3dee01dacb722f8d3cbc76b4a35ae634224216846c2968c57cfadeec771a7d3ecad5ec73a40a73934105590c5a52848d4ab23626336a2e1acf96a3390e5af7086143cd4919646b77cb19c7e15d,
    0x32ddf11a28f44b48218822baf4a1316435eb07383c0f9aa41242c62ce40331fbfe799de622792f8ffb48619d74c2166519ee0e599e62770ce7cf83fd3e2d4c406bf861f5e49f9f08a1ae074cf36c2b70ea0e6cd1b8342e20989f0e229d806aa9690971d7691849edb73a1ccf4ee61e656a] (by decide +kernel),
   curved gateData142.1 gateData142.2 [0x5aaf9d6d260ae0372bead6bf8a85781adb2e334ad5dcef4553f9ccf6d3c113cc357f6ec9e2ac526d3a39896ff79e41aa28c8a712208664e590e1f5744374ce195f32ccd9ef8eb256b911acc59a348ef3010eebbc1d2ccc9e9eca0541276aff3257b44b316cd4e42b1f94d422b76624260b7312e01ecf08ac48ebac7195136fbd08d4903739cf0384f97cfdd84,
    0x8e7be4dbbd8f43774d9fe5c8f7012f17cf04fd4ce30e0de942f4a6ea942f82c56c7bbce2af0e26237de96fcfbd5e04d9822304424806924ea6d5d90396c9e7001adb8c504fea9b499295fec00768c9c70291f8632063f9e681c2420a0a1ae73fd42983c574d4b113a7aae5b5a892151c3e59b1587a6630ecf07eb5dbeef9ca56152e5d70ca8e89dff637066dcdf8984204,
    0x9d8408413a08d933132e1121a2c2a0fea65dc5be3e2c4aa31157a6539af7f45099f61f80671898dac6cda08eaf0554a699b97c114883e28e7fd2d79b81f9c2a037aea5c6f0d030cbdf6ee58437f550013aaf039b0ddee2eb5611ba9bb8e27e2b7a2f4a3d8deccc837d32e3b8496ca2eddf0ed8e9eb1dba60a3fcc740f4f6d9a1f6df9ee9416215bbd16936ac8fcb4be52e,
    0x7e6acbe94262aa89695c1151e1f714a4e3628378a4349aecec172c9895e5ad7ad050b0292d690190121c43c208e07c987f7300e03a49b5a4f9e95e38bea6735fd9587fd1b89384eceb743f80796f70de548384af3e22f03f1e2a6f07fccb8b01e221af67154f11894993984c7c07ea8a7b512cf3a3613be4c231adef0960da0dadd9a02cf9c1337e82d34d304674b5bb2,
    0x11a35f2dfab97df49291d2f43b4cd5d467c8b8fa48699d0bcbd5d4671fabe7299ab372630f3d55911734e81fd77c54b9c7109387f6348579c046b431de06affc50694f0382348e0b2f31ef76ac13170b16a75ca1705b614965bec6e7aa0d256bfcc8339b36bb49d58c1379f7fd16fcf80bc6f016fbd3286bf05b12364552ef17dffb914149dc4086021154b5b52da792b2,
    0x1a7bc4321c37b64462af3711e0d467e7d308d5e7b517787fa584f1cb177cab41dea81cc45ef07e69d3e10e7563f2a27875bd4e11f8bbeb46b55c20fcb666e191092e30368debf2bbfadb9700a27ee80b8e] (by decide +kernel),
   curved gateData143.1 gateData143.2 [0x101fa200a77a07abb1ecba88a31f4221bf79841b694177466a0fdd348b3d9a9b9622a4b58bdd37ac5b1cc9ec28ccd600f093c86663a39d0876e488bd34094686a61400a87d613fa4f23dada18543646eb6c04dc5cba2958379c5603c0993c373a86f08f3d59a6afe1f49e92706a65b2c6acb5c1e80e,
    0x16c90a51c59de979da68a53eed182c4bec7a85208928f121342f32fb9b7399883e36043656459fa2358b8bedd9f93cbdbe72b70b0d2a591f2196ec594f6f9fcf89610b6b3a30aaa2f6cfbd547bfb155f4890baac3dac9c8b26d2c28ce3fbba0967e74d6112645415462afbfe22f7a4f08fa16b941f35a44e6359e309acfca571,
    0x2586aca2ef9d7766dcdaa63d797cb0fe5a9991778235c386b6babdfe2ce700b2c6981399e24f5ed47f2ea05d5c202ef98e92e94d65e6c5abae95f7819b27040702758646939601436e2bdf4da402a8fc2daf05807ef3aceaf43a50d158e1329a438cbdd929110de9f81b53c12] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch135:TileBundle
    (Certified 59 68 (cell 320016805120512))
    (Certified 59 68 (cell 320008010241024))
    (Certified 59 68 (cell 320008020482048))
    (Certified 59 68 (cell 500025605120000)) :=
  ⟨curved gateData143.1 gateData143.2 [0x29fee8ef73214027ffc6bd1bd605ffc4185a2a8ccfe663f120e83855f68e6639bc0a193eea20838703358ca472d30624e70a143d34e9c37366b5aa885059ba7655da4c4a00aab74c46003a3d2ef8c471d850b649023ab52f1fb08d0823a2f3544eb2d536eb48bdaa92ca825870a5ceb50074d937a4973b80d91689b244baabe9810e3ba,
    0x433c4f3f5525aef0cec3bed3436f12f279fe4314e5dd2dc79e68b693f224662a5e670ef808de497f7dfa9b62e593e98ff2573bfc0ed950393e8cf69a550d04188c7ee399a56289d5b1fc376387d7483692ab76251cdf906ad15aea8cfdf5431dbe4760d6dd992f2257d48dc7ecec5f9156fb6049afc879c7c6e02aa3351d34fb299701355f3ba47c,
    0x4b30a56b1c36dd47df5839a0668ac502ea1f11b2a6d32e75415dd96d62257af4b3f5a2e8eb0d72e1ff624aa71f8d00a9356a12ae55dda83fc0b753666b56f4854b78fa17a9f5da4e267a89125c37e97021afb768df2ba5ebdf6dc9a13dc92a793ca3e4ce06506dc06d8b315a05171203e74132fef1775710e70e15a78b4500bd7e6a2d44f044bd88,
    0x135f51c54a2a93111e111120d1749d9128d09b6b2fc1310d5285e2aba569de006a46e18a5637c9bae33e2dd4642272667ad803ee8f0b258e385b5238eed1552973556ac56ea6a5db25f81cdecdec59cd66528e78034a483c79c2bee0528d49960dadb58d3b8e13def5583a229f77a07cbd33a720fc0489332bf8bf114e59180b3b73cb8f3,
    0x229919dd794944195436c9ec807bac87b914623ea4bf98bccf953d6846095c85e5d605cc916eddb15c91fb3b3f410956594fb08836e3af79881bf2abdff639f9b5966fc9382c9b68cb4b1a4914a403335e] (by decide +kernel),
   curved gateData143.1 gateData143.2 [0xa71feb2a7f1e324660c9813126be953d389e881b6fa95b3744c5a0added458fe59d6620bc4a2885c50d8b5cc02256077687146fbfd40fd4951a9a8737a163be5fdc68f305a218644bcc9c4b5724a2d9e9e333b8c11461bc821a01b15638e1b712e6a5bfe8503730dad6b4917da976c868a6efc3c71e8178a2dc0dca7f1b0a11dce68f0b27f85f12a10a233b6ce89c599d5e1d378d90,
    0x10b7c298ba9b8b66c36f71d134caa4f695b7cd4b7aa50d4109782a5a535ba4ffb5c1b9ba30eba4439aaf1fed2739feade13e41b109c79396f4428bc26245456bd21e52ee22675f4a31944bd723075e60209e64adf3cefcc2547894f314c3d3eef8673cc215e976aa599c2a01e27390dae9026978860715b236d60242f0ec5ca7537cbdafcc167dd8cb750a8308553d4b1755afe1ed67db4d3dd68,
    0x1236aa9a97562ce4b4a2eb01f8aaa7ced1e85bca9f690d6b55b0b96f974faf043179054c0cbc19bd664c8e1ac817aea715bacb8116df60a8eedd3126af72c3e17834fc8a4e3ef56f09568acb9fc7e5c70448986149f0506f900a41969fee22640712f636385605096dee8589d6dadff60b70f4a089b5143e4cb9b7c542b853e840f8776ee725e6a2fa5310cd8271cd7bf29d15e33409ce2aff2cc,
    0x95dad9b3ad1f6ba646229d89c796908e1750180dd93b2f55b30dd1608f2dcb9eaca93ae63b7d6275794996b645a8323473c8bbfd46bf2e6d87eadfb7dd3000975bdb088e0c683aab1bf248e7d10b8338c96af0e679748852a544179adf47cbcca57bdd38ee6854b1b3ee49df94062114aa044d7754af7a6803096df57af8b6810cb5e6679a0f1f0a4079d20b0da8fa207a,
    0x398e5f730792bce6c257598d8ec52e0e074678479270d73d965c84c7ec4808a978f83978084b31cc463c2c8fa6b6d73795ac32543a274d262447423a3dfe362e5ed70250438cf402648bd80982d8c77be2c339d41daf450433cae87d8c74720d7b937326d0711842bf44972243af4ccc0b87efc73aeba775e585cf73ed86a1a54d55d69b679774a80cb806123d97171bc,
    0x1d15fa9ca835344deb630394def693925825cc359554f747b6dd406198c6a82c6b415c51e618d0683e2a8a4e52baa44a95caa1497787b4e436c646dc43d7da35bf383c9e88424da99ecf6af4f44688872e376548e53eacb89766] (by decide +kernel),
   curved gateData143.1 gateData143.2 [0x1098d8fffd9e873e9c0e0772eab0881f81b6d09ba2d01374c7de894bdedf7508e7e2914fae3e211c50eddecb54ba906bb635b96b3628c730f167cdadef39223f3ffc379935d50a326bc993911059ecbd35568ce247c8728b6b6b7bf5fc84a377ae7924eb02e254f9d4f2a630ca45312aef38eeabc5dbe96386f1e,
    0x579e51f1181474e7d56b93ee60a8cc6958b6baa2c3ff8961015be93b231d0293452f3368c49a0dfa6f06c799ada310a8e4f87eac51b47ae98468aafe2a49b06f3218242e486ba11a] (by decide +kernel),
   curved gateData144.1 gateData144.2 [0x38cc30a731133c2c0090284744cea9efcff1b8865c6ac75ddd3893bf15cbd23837081bfe32e35bb39df24e6d33ad30112ce3e184b17bbc08f34d2bf75f9e736dc72348de8be10537b87ad75216ad297492eb2b57acd1dc807a433a486ca8d693aa748fe922afda5c71d12865a12d71c463d374c548ddb38f021450bc1c2b06892668eb21e1638de8c0c98b520c866b2e4c8591bf8122d262f10c727accc755923fee6e528c1df40e,
    0xb3ff779f55463684f7f81c2dd4b20b995ae3f2c7f2f0c903e3c056066a09179ce0354d28def0cf98a07fb068859f1faf1f86292fe4ff3e534b853103735985769d324f8cc2dc280510db750441ad0bc05ddd080f1bdd4b63da0d46d0bb3f1a2ec3bf54db7dcb816c5dcff56b4e13a05d6a3e6b9703a8d5060b06e6f22d9f6e861444d1d4a1c3efd1f0e1c8a33b8889e1104b3ceb1678ad5700e3400faf0d7bb1998f1793252ea449b2447909cd75628496d5c80efd0,
    0xba37bab3e7cf8ca1d1b85b757352ff6000bf5130f3984e8be9cb92a9679302858bcb081b9093b67bbcdf67f213d4fe7ec81d7413e9e8b4ed9acf76b5ecec311951253980d2b84a62a326f32f316339e14fba990ebecf034103b8bd395f21a40460efc98a2125dea58ea88f80e68d89f1007f6328067cd6c888549f86629add2c560f47f7bf2928b130fd3c638b2cb7b51d091048ff53d223c89ab458a0983fec08cdaad5230d33ab7d05393734ef0b7ae2ec7e7122a,
    0x2ac9375631c79dda345753515bab102f1443cdc2426bca2878ede2b54aff6bfe34a4ab6de4628199248dfae829f2f206419e50233567f78222df4cb54c9c415bb3a942a96c60e7b23b530dbf0ac4e8116ca0b7beb87f77a7aa5d05d33a6aac8fb4acfdbf167e6fdfe638d8d4aabfcc03ecb5db113c953eb7756dfee48a11164711d6219ddbbd462e4b587698bb9b14441eb8f5d1679746abec45526f51b8da568e2da84,
    0x26b2f7a9caddeefded24511b628096baa5cdf4ca8e2c653d3ec5a34a7dee1b0f4f2127da990831b619cc99b6ca1dc01ddc22fd9fc307039ca2e9ab2c2dd9d0a9e3ee0aee81dbc11c5618bb9f658a333078d3c383e24102df14205e62d792c8e19afe861326ac363930d669aecaec74feef01e7801ee66f3e7f1bd8ce901f374a3f56221f06bf4c9d4ce191eb46b94069d66503bb91cb2be006e1dddb2efa,
    0xadf9baf2dda082d8d9d9ba3a8b578e678746679b072ae4310f4f0f3c611ab4207c27957d334484d738028aae923826d69b1dc1c380b1baafddd4ab5f6aad8ee718a4e0914434487f5cf560a19088f0552503afe2c0c47d9a6233632d64a1416e323b40e9d188249ebcf0e2af0ff611f5db9c90e52aa239fb02bffa8e800c7f261d1db13e74f26fa93d3693e1995a789705eb4aece6,
    0x271525290ade389ada5938d055a70b87a5b14262488993726afa93342b74d6bcc8ce61d2e8c73f37b2b971a4995762f0dd6d8f26768df5209db1b54228f99d4d3dc31e697daf83d7f949a767dd4dc8cad52f228e2373eeef53fd9db14f9929a5903ee4db7c6d3ef40481cec02c9cbc047de0c4cf8f17ab5a8171a66b3996f06423c826a64446c213df,
    0x2946068657502097f1eae0be370fee4a7ee02f2044a75c68a929d13392390ef1dd90ebec8ed492f803704a8d9689f8f18cb299e065fb19ab3a57c7fb134216fd90ef07a235a1624f32b82e0ce] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch136:TileBundle
    (Certified 59 68 (cell 680040005120000))
    (Certified 59 68 (cell 500025610241024))
    (Certified 59 68 (cell 680040010241024))
    (Certified 59 68 (cell 680025620482048)) :=
  ⟨curved gateData145.1 gateData145.2 [0x12b0105af7b93356048a610702c4e1f1d9e8609e40655ce16d499fea12c373593b2876fd1986d5f0a5a2f303c10e0985c69a8c3f3262df7765feb58dc8b449f739bd3e249b5d0de35f4b07cc5c5160826bcd0b57785cbf23417bb96bbbd2516a5f508a993ef2321a43f2c03884ee1e994cd3bd8dbf9901cc514cafb8a69be7ebf9a51e3931623456e1ad6538bd3fb8c88a0b3dd430ce1be435de6,
    0xce6d715ae5a07e046f079ef74527f7f46fa2170ca5a6a7f333840d22b83d39c1cd393dd7b4ebd1b6f7b8d3cbf38351905ffddc765018762985c9b129b288a8607182c7549296372f9ba46aea97d850abcc9963046564d1e68d8a792d54b7633678d646826a7abc5cd74fb69010e008b186a8c31df5bb604deeb0f003e411ebb39e25983336c54cb002fee85eff2c7ef45811d0e62b2,
    0xd4cc088318898e6018c6bd7ff8cf13f750e70eab051dad477580625621b8d86133f2a8360d5474c11c85d1836c30c96b612e13b0443a135d90326574c1abcfcdd65c07519e8cca8baf3029191324cf96edf17a57e9511401bf83fcf2cfdd8d71e94e47880dd7d4dfb3ee7fedc0c391afa7c67240cfaae569dc35d6a75024132f4c688dd37a9bd0a6fcff843f2a0d500f9b0d3a505ec,
    0x96d2aa52e91f1418013b95577bab89ae625e353c4009a66c0031605ad13536ece98c27f4a5e4406581f456d65ee29a3aa0f3f0d6ad2129fc6ab449db818283c32bbaaa201ea77efb00ed171b46c4912af26a3a3c04f3a60efeae525f9b983231aefff6b8fe6d2c2e672eae02a783f1cecc3b6eab56a9cb48161e149e4d8e86e31c2a8fe8c04bd65af234927f6f43126188,
    0x19bd68004dfc41f2ecebe3f42de74ada345b5adcded6b398d5766a9240a3c70a656a1bc1110d202be6321c9494d355ef96c4d82ef0ce6403fd1dc86af3a9944e60c572a0a70b70a4fd77bdc1a8ceca1fcef55a9f7a53be18a3d40002da7d26d9ebd4a355ffd4e1dfc164abd2790aa5d48a1c737102accf17812a58076181f64c31e28d4d5527a92,
    0x5fde842ca6c0309f72f5c7897800a216f183dd024d8ee7aca7559098ed12e713a4143d9534dfbe1999c5a099b81641cf9f2f537489186f151ff5cc12f3d5351e3b9dbe47447c3ec9cc137a231ce1a785d130830a4de97fa5763cf5afc652cf8f36fccbf7e0ca00174d156a601d7] (by decide +kernel),
   curved gateData144.1 gateData144.2 [0x9f3d32b1ac182a486fa47e67a52bc15f4ae72145d7c6c5e54e51e5480f9eb77498164ea497d54dc1037c3a82b0f315aca3069c874792ea83bfc5f6c0f4fdf009fed9e2d8563274b94efd24f1510405578a58ee1aa99693c004a75668ba6edc0f38f64e5924bdd902237123b002965e2813a16ede266272814332586d773954c3a4083c094de2b48c54d06e565b23e619f96f6a3a668433abbabb962e004ab580181988397af0f96efa5764cdf645d5c617a7c0ae43c,
    0x6fde42f66c2d68f8e680ab4f593262064d6fe13cd87a6cd27aea3d6d87cad5ff2ca8887557f644b7b74e98f65b8357eeeb9e76ad8e905f09fb2eba5b99dfa0c2d12f3c495cc3a05b5ba887d4025ba84b1aee3cb15b012d054fc55ee1575f2ef6a87c791e91eb790ff56bbfbff6e6b98c1f3874c4fb19faf8c912cb7761c82e5ba29ff86559565f9347b81e76ccdf54e4aa258ebbf6a2781246c44a130de7192eaf232aca07e0201ae7fdfaff6eb83d69e2,
    0xf7a555ad68184f06f9dad77e447a06700b6d14bbfde7c3fc51edd2969428c390336dcc57e5facd3e77344ef6ab3fbff72b5cbaa2a5c29a2460376f23302dbbd83d4d0ea896e6a2b5c8ee90f92dc2a11a86fb19f825bdaa629ae9bc044978b2ff9c6ba5b7646a37a575fd2076cf35ea45e90028f9aad22e6c179d5090ee4ffdf2228392291b2bb85dc03aef55042b6c4ab3d0f27a944cce17bb51b7f9a616b8a0615bb71710e63b34b518d4113c991034dfec115d627a8a20e5d0,
    0xae072f7780071a361983914255ec0ad08e2500700a37de198f88d9f30077544e3bb1b500ba444b3593c7ef29bed7ad32d5f058064b1760bf1048d3b6a1f85aa27d643726b5d1ff88331574a1a3195e101e0d891977483e230ccde1de8976ba33cd254fa19c98aa8d80494a731a28239d735be934298a155defd8d8e1f79ec33efc7df7e5e1e2ac782a12bdf58ca6b496bbb208f88fbd0312464b3eccdc76eb22ff9c930a4e6fbbd3e3952e0a861c18ac9f3b9a19268,
    0x3c2d21130f94f81eff9a8a44fa063407ca83cbb602182d42ba3433e85dda1ca712243b4478d82d4832520b6704d224dd0ba7ac531c4e9693802f9c1dc53f83188a667aacaa5d843374ea11dcfc7cbbbd539c90dcc919995641015114519cf7f4b8b7d19c928d82580b3b07f0ddb80ec08ea5b12632636ffd158852f6210f4f8e6e30d134509e8b1df3d57d8b51d1d612427bd28cd4a34b9bf9f5827741a2679f1053e88352269422,
    0x1d5c3271d18af63de003f4d1170542ad2d6ccb959b12b313abc97f68172a48a1a5aab5ebd53ffd6b0870c36420631422454d547288b6c9145c5bb695275ee11326fae29ca3dda9990750f538fa6b773ba03b4f33156a16ab09b1f1dca337f605485b107e70a1ff18865745dfa304de98a099b602e5cb69c08eb19cb8f662efc9290af05141938b6fceab8cdba1e69cec,
    0x1919917c3ce4a8d4da054ec0b761509cb164998c30541d3494df7c94cb4cf8c12d72e18807e17dfbbc647c307c51dbf7160b9a8fa3aa8a5b2a6d31640a11724dcef076ea2522e3336bba72a846b5b15edcd7fa20d16] (by decide +kernel),
   curved gateData145.1 gateData145.2 [0x74f28b7a91f6860e1dace0dcfbc9f3af83db99b1332ac3d10ba64226f58e8546aea6af225bf1849869c91b101f268379616604ffe98df55b427897eba31e6d78435851a91293806d944437c03593c53130b02a95d62fabeeb389b6916f5f431a33ec95c299000a9a17154115531fee6c14cc6f99263db3df2d7507fb091bb88794abfb88a5924b3d2497147263e2629559c8942d1ae1073e4153b0b80340474ba7b4fe5d5e19f3f3938afd9e210ddec69e,
    0xae072f877e2ba982cc8c828fbab99a96aba73f7228503b65256d22e7779b69dbce4b19a87263561edc8d8e512d13067acdc1f4745bab12f6105db57d220c4a84def0aa7fdb399420ea4d672fde5fc6f026955a6f73444e4586d0817d13b6a002ee9596bae3098faac746659eca2d3d4d84ea9d8db6a9bbe205958982b0c1f3cedc0dd84d6c08a44af41d15757efc74b788139ae24ce855c135cd70875c636a6124ee28355b3e14a0ed748eb7984c466e8452c39c3d8,
    0x108e8372bdcd43c2c468759f3197e16f355ad472898b7d70aff2332c99f7ec2849c55e9a874c97b45616f885801c310e7eb3731ad63db5b42709c26756c12d8697bd3c32c7454b662768b2588141d9c8fef75d2eb89ab9d5c820249d60b749bb1b6b0c2312d532e609e3f6f3fbe80aba2f9b650454c87a47377c144c4321c0ffa249530d7f1b714862282993c6bb55e1222179bc9aba60dc09385fea7401f3e1c4ea20cc483504e8919e87de88a8a1afbb103b5f87c95d2cffdda,
    0xde83db06a794da72539f321248e14d20b5e8eaf8a2ae701b8bd0b8876c5d09b72c064a9e1f75e5385b3b087c89b8b7e12774f36698cd710adcde4085b32eff90d40a0002b19c59b5948d17254c90b964c60dc1ba430e4768e3e1628761c72079ae496175edb2d0385fab415581c0b1e7547b63151f4e4c754fbb6da06a9348218652f3a07a9e88c486e9076d41622d580783b5a5220,
    0x1ff150d81fcc8c78ddfc83c2b8b1996c34e703076d6c72d86e2866cf440a7fdf1f23787cf151e16d13b91024db4c12bca0306ae9a2a8867ff07bef15f3313167b829c254f96c123c327affd51d5d92fc5ccf427ec7786d1e7e42] (by decide +kernel),
   curved gateData145.1 gateData145.2 [0x34fc3c88e0cfcf075c92e6e953be7b2ad4488ac5064328af1eb4f37ffcf592e10475bd4e7701f08d73cf15c6268791553953426a796b393da6fe72ffa1f4269282d167c9b2b6a89ebb55b7028d7c7ff1ae953e36e30db1e63d0c074b8536301a68bfee38898cc4449d166303fd7939ab76a319e2d22deccf5c5df6ccda5910ea990d98993f5624be,
    0xd1824faa369902f1b9c97ceb2658386d6282331070a8ea726e3686f1ad1159e8316b46a13208b73472f6c05a7a7f65324a9f6e09a8b77424968d820c544cbeb655cee0f204b46e83821354013bb1d4e383e9deb49ec1c5b1b622664abfff069e0c398af913f23b38554b398251067187da3b8c0d986,
    0x25e74a3140b3730d4d64ca3d59d2fc1d8166560e990d16b471e41ffc1da35a2699251fcf7909bae98a488228ea2e00cbfc9af9bd0879959a29fa] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch137:TileBundle
    (Certified 59 68 (cell 980054405120000))
    (Certified 59 68 (cell 980054410241024))
    (Certified 59 68 (cell 1280078410240000))
    (Certified 59 68 (cell 1280054420482048)) :=
  ⟨curved gateData146.1 gateData146.2 [0x603371657c9288b2fbcc184c6e5b9000ab4b9b86a14a1b4f680d83af9c6a6c000b50f52749fc5f2825614a2933537bec76d710c7ae251631d9d45ca063b0b4af59a9bcc7c161ac5879badd70732b7aa767998825e363c4b3b16d4f5af9b85cfb4405a721265a530225386f390b9fef04b2353aef4a056df801c441783c2fa2ef91c2c9b555193618e13a9a758,
    0x646a19e3a583162bacf2dfd2fd76f038899f66ffd188bab0782204025b9b8e67527b3af9d7fd481a14d29e19e4bf393bca51bff3744182733c950158c231782aec40da2778ce2cc7aaddeca3adbf5f31d21fd1a7accc74802c3665b87bc2c61c0b3db7c2c9f965e4f41f55ae53552069c2281f40aa277330c2f1bcbcbfbb9334919fa7f3e9d8631f433a9bfda,
    0xfec7aef7a40eaecbb1ff907689eefc85b3394ade818bf20ff1aac3771ec220b8d31f25512c4ed5b1625398f406b70a5ff053fc5895e9feacc9bf06a69f0a50da5a36e60132a6a81d8f7245ca4dd7f8039067d2cd524c39fddbfbe01d9160e45bbdb2b5118005f6eae4fa4220379cb36fd6dec0305eff4d75423094be6c4ae3b32f4f8,
    0x1e5fcd874a44cd44bdaabad21a696bea631b8831f97d9d5736ba3e370650ba060fb1d058911dbcc5c9417bf95273de77673e10e1d354134d815915e27b662c231c1a851e3147451a] (by decide +kernel),
   curved gateData146.1 gateData146.2 [0xac176d8625134401d3e303bfb462d0359d2f2833750c746a6e46f10333b1b9f9d86f76b483e792d212d77093eeec48628673d988029d612c255b62ec60efbb150c4377dd60361dc2219da9dda909d4b4af0450bc3decd017bfbe3fa1fff4b9f76d9352c5990dd253b9e66cf3f41b691f8867f8d007bfd9a842c59e070c4676679ae3379843a293e14e0cacb34ecc5ce225e5e572bc900886c576136d27754d65bb3a407cab09592bb0b23d7f1896d3a7553a7e83000,
    0x1c0842e420ce9a3c327403d3a638798f20471bd0793eb965e351d529c778da5b9a27b5ca64f71078f09fab051a87426ddd245ed7fc2c7eac330c79757edb23f0eaf56ae72035c5efe1cf7ebec7189a09a7bab077eea0fc3ca12265ee3a7f781962a5cff677a11c8d79d99be253dc43000ab3b178d96b7a8cc1f6613b0afb0149bf8e22136a60870bd357810856520a819e444a1cf66758db1040197763aca0,
    0x53adaee96162ba64a614d8143f3a96bae9b5e2765fde0746b3a35d392585f9fe82dae71bbf617db1c5ea0a128e7f99dc6c3f79ff1436dc375374c27c1206266bd326b8e3fd7404953fa0ba9d3981fb8232cbada8f641c1c501c0d981287e9de4d48e7e3fb50bece0e986603494001f545f07704dce4f590a4b9172e92f1362d] (by decide +kernel),
   curved gateData147.1 gateData147.2 [0x8d844ed82cd75d9a5a36f3492660cc387f2dce9f1a574b16ff9e603423ba4e7ab84b6550d5c8e8fb9fa07041564f88d08fa306389cc50a6f05000b1543d01e7d2d9185ff765641173a0029dcba11ded155793b29a8f0d6352c996735ace5d63f1e0a56a7ccfd4c0f6f1c25ce53224d29862253d3f3aa861bec5a4d56a758ba9c6d8990f849ee03a1e42f782f0c8cf6812a,
    0xc792f52c5ff3cfcb6b2bf6929af9559f3027888236d17c10e4b4eb9ff622019223aa20bbbf9b624b0bb16edfbb1c7c6d4615254737347aaa2f6e7285a6f7164d3028971baa652fb5073e7765a1ca4df889df78c0b609b084ca69026afe644a8775460df7852c1bce5bd75c832be1a3ddd7a9f30db1f8d42498363e190485756c20f075229,
    0x1e34732be0cfea17ad3659dade15901c7ca6da62fdad2631a991cf86ecb13c8b109daf0e94531595c2c1650f76ed57e26aa5a7fc41e99c4065d4d9fbd4435671671434f9873be51a] (by decide +kernel),
   curved gateData147.1 gateData147.2 [0x24689bfde00ce6c738b0a15281eb16efa14c4fedce71c2116e1cac6927717bf5fea80d1f781325907fc7df9d205c53ceadcfee8d425efcf203b2c84a011c3c68db152634cb111699a76bd50e51d95e2354c68b33c548ea77d0832f707d9520d84f200c5a9dfa76443a425e569bacb78c9ac8876474fa33cd33b4494ac420b30a7a79494,
    0x26a459511467fb2be9dac7d37869eae50a68aa966100906c6fbec462124ec923115d5006e7381222ea8923b751716fea4f8a46a8fd59283547a958ee89e1af4751aa42e27e091403154ef20e2f22cbc42d2a9187e0e9fccd1b09c92c60bf5c0f9913251d6fce56ed38e4956c93810ca7eceaf] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch138:TileBundle
    (Certified 59 68 (cell 2000102410240000))
    (Certified 59 68 (cell 2000102420482048))
    (Certified 59 68 (cell 2500160020480000))
    (Certified 59 68 (cell 3000200020480000)) :=
  ⟨curved gateData148.1 gateData148.2 [0xfa6d15f84b14c9433febb62372111cc3b6cf6ab7a49b145f881a6f22d25cab6a0ba6cd67b40743a6d5464ead1a19be013001b2aac1d6385ffe134101843862f745b0435e166d71423ea95fca4c24366e38616c4a61095a6ad2f3e952cf869cade7b57057a262acd25ac969a19975c1e75757ecbb021afd3d0b439cd7664ece11b57c59873d95d9c8a4cb5e65ee44aa0e17eeeb23adcdf7c05b2177f038eeb60362730dc2de6a7779b7892df147632aac95623fce16bc57cdb5e0,
    0x7642a8de84ae49c946a101abec1ff0863b9ce4ac7b4b4a42a30363c85935254a6fe80ce8ebd5b1494d9efb261ee70aaa6d53de63ba3684719bcf46a53cfe4ccf541a2f1c4dcd18022bb853ab22f107c344c85154869593974b464cb93cbb89cd95e85faca1a4f09cecaf51490e0b601fa8e6770cdbd7d10223de785f984b75620c920529508ab12b4a30112e225636efd03ef5a3c0fc8ecfce19e7d3a7205c6d9f7985d6822ed6b5b4674c96f48fd079e4,
    0xe4d959a41cb4ecce3fb222f3ef819aae0daa5810d7fb2aed750ad04ca8bb14ce317c03e170d62f28c3ecf8e8f3039c46bd0518b565bfe234f094850d5ec9473ef16e05cd318f8db9427cff8c2d084c61001b35d96810364532125335e0d481cc383da3ad847d3667d97688d3d1b882c269b3ee4039cf4aed6ebc0b57638210562b146af6535b6d626f5c7e9ba03af555188cdf6e39c,
    0x64f4629bb2e4db7aea13a644f7028771096d9a1bd613db0c362d562d262b647fa310beda91f6de1303ec734797734bd72d51b91097f581716cd15b406abd55bd9252b5455204e1003a5db86e791] (by decide +kernel),
   curved gateData148.1 gateData148.2 [0x11fce9defeda27b8293fc87a44a7cced64567a690eb9a705dd609e0ec7c2434289e5a1ac62dcbf8bdd4f73ced8ad05bc82ad49e25ee43df06598c5d53b62fd1a6623cc339f6321d1bc0585d3af5a363b9b47e9633334f1bd23fa7735fe6341bcfad8d2c044542a6d87f] (by decide +kernel),
   curved 0x25d07ca92c38023dcafc6b727acc0aa0e0b7aec23c3455d3fa221740b25ef7995e7dce9151a91488eed1b4865dbd2fe0afd0fd8ca3ec4399821a8d5533df0 0x10cea5379349cae66b6652dc36 [0x115d8e389d8cbea9d77b187a07bcaa3a477eb165bbd7153da0898c6405908fb670d7ff3f54766c21afcefcc7ed79ca19284a4a0dee2c2e53ad0e9e165a2372eef1e18c5c5e21cfeb78f57492978e57b7753802f874e431f96087c819fd3429a8e432a5a0b51135762c1] (by decide +kernel),
   curved 0x275f39be5b4a5e4de205d349556c273ef09eeb4c146a1671740a58b80e7472c9e253916c141d98e3a3a861332927f6cd290e8d3d3e661dff3e0bcee792c1f 0x118a88fa98f729b39b215bcee0 [0xce9782eb0dd9a45cf7ccadd144661292d68da2b041c8ea3da626be91b175facaffb004bb0550ea7ce5c038e4be18c7f960ebb14e27d83006592f9b] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch139:TileBundle
    (Certified 59 68 (cell 3840240020480000))
    (Certified 69 77 (cell 6250000080000))
    (Certified 69 77 (cell 6250000160016))
    (Certified 69 77 (cell 12500500160000)) :=
  ⟨curved 0x2a7e1d66207043c404bb96fbfdeeb3e8ba3b27b282975d7ee30a37448b2e69d41203d41a7d1ffe2e6f3f0f088401e7062e975a2106677b57cd793367e26cd 0x12f8405a367e9d805ded4a20c7 [0xa1936bc4c6fac99fe5df1d1c31b06b9364b2a124be8beb4156c4fb2b952e60f3440a212fb3e11c581cb57e87fdffa007d3bc56b4af48791d65825f317ba66271] (by decide +kernel),
   curved gateData149.1 gateData149.2 [0x3fa1dd3db1f3cf7e9c95f27096c464142df2731dfd0eb62dfe5d86a4fb1cabcd1ca3888d3ab2f675a36cd5e07a43bdedc281b05c88a3a8f1cec9f2bb466583886d60a1e] (by decide +kernel),
   curved gateData149.1 gateData149.2 [0xa7b4b94a64905c1b4946544f9e806715f4c70cafd4ab91c6d0c8b1a2d79de63d6f7e979a937e9fcfed94cdc14a5d365868dd98ed38552aa1eace] (by decide +kernel),
   curved gateData150.1 gateData150.2 [0xf5db931dccc6ece182d7454d842868412c0b27063f2185e8a771ce2cbd209dcbb06dcc9c7269a9a249acdac9ac7c44a9d2e732e375fc916d9e3fcecdcb85e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch140:TileBundle
    (Certified 69 77 (cell 12500000320032))
    (Certified 69 77 (cell 25001000320000))
    (Certified 69 77 (cell 25000000640064))
    (Certified 69 77 (cell 50002000640000)) :=
  ⟨curved gateData150.1 gateData150.2 [0x967d885eb36ac9c069cc4524e2db1ded0663fde51d1cbebd4928e0f1e6b43553e1cc607a2f451cab5d6a77e7398cfd47d9b3a8e033adb28bf1d6403278c77527a1ef85ee83c3e6] (by decide +kernel),
   curved gateData151.1 gateData151.2 [0xd12ea17b9bf6742e69b5318f1e06d05eed291ce164dfa0d83969e93b8d2f8967fb0aaade0fe742e3eba1cd6047cf41593a82e312266c3d7da20da84f6b75d71e8def74039f15ce] (by decide +kernel),
   curved gateData151.1 gateData151.2 [0x223baddbadd4da42c1c34e09537f6ee19987a2800966256a8507a08b3f36e0ed915af0bbf862b858be7cb4ae6e6e195d59a88c15850210584af775f8848794bfdbed8edaa809f97e47e8829f64c2631a6a12840c4b75fc224c090102da1839f69925f6a] (by decide +kernel),
   curved gateData152.1 gateData152.2 [0xc89e1755e995865327cdf4336ce7c903ae16937fad2e4f14db6e74524a656ece2d7ce986ac7c1fb94b5ef8ace0067da4d3f1f50bcf30bfe0337c906c6921680788f428626b0ef70ee26b771f01f2c258a6dbf478246a4e8cd00ac410df264b380059a929808793c499871c8e209694cca2bfd6652527473154bb5fdd9a3c2b3dfb1a8286c0a05322f08ea2d6d32338d3d310ba5a6bf93b749906] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch141:TileBundle
    (Certified 69 77 (cell 50000001280128))
    (Certified 69 77 (cell 100004000640000))
    (Certified 69 77 (cell 100004001280128))
    (Certified 69 77 (cell 25000001920256)) :=
  ⟨curved gateData152.1 gateData152.2 [0x14551ca1ade5c807c2875873e6f31c100e87918128985436265ccd2a874a05f4e23db00eaf45bc2e99bbf0cc05d4a65b467dea71385fa8b29c10e3d6ddfc7d1186c136cf57266c96a177dbbc0ca1841126d11663640b6c30f32569d3038c7186833aefde42addb60,
    0x2fe5d77c1c101fde9205464f2c0f35685fb6badc2ca44933557331e712d3dffd19f6d35c3e923a76a6931fa2a1a0343d2d1323d01f78507234c97723fbc0eac5956cfdc00dcae34c216cb52fe40807549304a4520226e18cb0ea0154355ee500c8e5ebc9219b3d51ae22cfd81be47d56f9d94e3a41be0e241b7deb62c12ee8923615cc5a7d7b274c3e4da7bcf284fc5b3a,
    0xf2ffa839bce29fd46dc9523fc520fe6e8430c1edb45ad8377007dea92fc582da9aad3945dee91e1f3f8db312e9c0a7e3c712545b5c3edc6c866e0c11203bf9e6f98a97cfc1d7e17bcdfb2b4737b77d8cfd2443b75ed20d31319d11e71dd382c92ceacec4f9c6889e29ab55c9d9b7be88db9a612cc159af599a995651f98160a388bf2c76b3aee83dc97470229739a70a979f607d40e64eb162aaa0e11d88a6009edaf8,
    0x773f8a2e1f5ee4612ee06f901cfe6be0f40a04748cb50d34480f10fdce7e8e456f694148a505f289e3ac27638ad5b5aad6804c016cf7efa2ff1671b91f40d66e2ea5e20279997e97ff828e38ec8c08a0d2c97f47a5956d53198845a2e4cd761c43a7873bb4c75af794528f610cfdc3318038913d1f5d74467849b9d2786b6a0511f0932dd031b006c22a7e539aaccfa756505961a01ebe1c4cb2] (by decide +kernel),
   curved gateData153.1 gateData153.2 [0x103ac61e5413213993c960c9c7c152cc4cadebf649bbe2b3b8c44d7b60ff18bc635e1bbc8d9fa20e304739efe886540690adddffff1601e2b13f4edac8334f64cf4f54d6b08ca858b989aceed60f23650350b593a62ffd0ab21fe] (by decide +kernel),
   curved gateData153.1 gateData153.2 [0x14e9d39c8b9fe7bc6290fe46306af088326eff28eb6bf7b785c0a8b6ddf69018f5f0c8cf99b7245e7c9590f8c7a092f1b7fc9aa33aa35b69c17612071fdc2f2df6a41ae466f4e54e0a7b03f045fbf4947f569421dfb234e48a440f55b564ca913a9e196d6542b70e,
    0xd3d1c25f2c806684087158df1ca4b808e7fbff2016a446dbadf9fd2d1b054d32f31f87a83fd510ee3da20d6de0d268a1e136017441b6241ae0ab01dced731b7c873ef706b735c6d1ed133db083153498c675bda70aa81cbdd729687c88c8a] (by decide +kernel),
   curved gateData151.1 gateData151.2 [0x1252dde433bb79fa5c920c174efc3f9328016b3ca05ce55d82b6997d98cc9fa2f3367aee149e49136f673816d2cc4ba2e20b723070c7dbd5bc88c058c1b0253dc236763eb89663e3ce2cdb7888561e332044281d8d274973452c80235b020ff8b716bb2236088a57c17e6e24041cf62852,
    0x22f78ddd146a5fec311ac3802385419f95dee9ffe816055338fcc0f9b12b196f215668b60076d21c3c4cecbb27ca92591ef27bdddcd63c320e69a095d69af84f54d1db861f4b14059c4849614dea015e9264166076cf8b8b41a5b2654241c48dba0e19527a5a6b093e1e96cb3128525b6c7dbd08bff8a583633ff3b05b7d323133a006e2b04a2e680e321bbfbab9bddb12a1255819e,
    0x853c5e0c6281532ff5c054a0610b8bf9c937401dce697846bbd66a436e99fe2c36090be992a7ec28f2ef3096a42fa68fe6811c633008a4f96626ab0d7877ba99a331e7c3fab109a23ba4a8a5f812e49625569443e20ad811cfe6d0b963136634088a02a36b08c50742dbed977773b58ee7ecff74ff4171c523bbc3a75fc4fac9a023347b7d431e3cbefa3cabd0730b2955544654e52ddc30e55db37a1d80464c605f1a,
    0x219805492e3640dfdaeecb9fb9a09a6c7c361ab4d4226329f4b599bca2d9f9afb4d76eff056743803005120f219a52e11c688429aebf769a977935dcc02611fdacccd60b390d98daf241038a5bfd6dc0c06c075c184154d680f378af3e7fff9c85feb155eba98c3b9193d87a441559e8621d57108f24658154b52de53e4e990af4baa6411d0bb0d75d288bd3f829c37f3a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch142:TileBundle
    (Certified 69 77 (cell 50002001920256))
    (Certified 69 77 (cell 50000002560384))
    (Certified 69 77 (cell 100004002560256))
    (Certified 69 77 (cell 50000003200512)) :=
  ⟨curved gateData152.1 gateData152.2 [0x12c534153c5a2d78a9524882e79e412e432127f3639d605cf6f765879fd92a40fba25c69e3c15b27493b67b3ac26521255430e282a6f38ebaa79877de952d0884242a311b58265dc5ec21baa2a6fc50303190a558658586240adf7116f513dc980d8d3c4e3536162160a255545eb83efce,
    0x2500e5b8589d73c174924d900a87edf46c9e7754b6cc22e49414db621246ecaff192953bc60b03e67d250e7bac36557bd7cd42505259be6a5141fb1c8aebac2de893feb09f3201806d2b56692517c19e871f6e5a5e45a683e97b552d9e26e3916cdecc8be66dbaf7dbd866974e1da61b422f7e4169896a7cdcb1598e7c32b708beb24e769dbdd13edc9317beb2c7307e19a937f681a,
    0x36c1d55076f5feccbb4f43bab8abd51b9fe4c09bbde040b99ed18ae31b71d2a2e791b39ae1cfd1ca82cdd21a269044c741dcc7d59a6f585f75c886027be31075407ee49810a1f60109ca9440ebf844a9c5ecf8adf97d69503be709d3cee19a1134fce965234589e456ac07b733c1f18985792722256] (by decide +kernel),
   curved gateData152.1 gateData152.2 [0x121a6a89d29bcad2ec5dd59ef5c99f497b6a99f94a41ee9786f59a7096d9a448f103c98f72e8410bff1df1fa932bfbdd94886706e5911ba0864ac68362dfcc9c88f4a4b34d38b306874d2799769816a3c3246245cbac463209b594778d592f5e353239fe036391b217271c1326595586a72b6ea41d8083cd9df2bac3ee8a4f4d8f9718,
    0x1bf48e7ce122dec9605ff36c1a029af1ce8ab3a6a20111c6d3dd71201147e380e0c98a9feef1deeab5fd972e61474458103417e8caa6389eedf21ff16384b13ed6c854095ec9d02c6e8c11a76f248cbb2923034e1c8730fd4532dd2226a8004978c6b90dd482f880f8e5813d952fcdd07ba5254d735e506d242ac12a3335ba457791b3b02ba180d1b610d341e6a1825022abdfac1297f63581b28ae6dd388,
    0x4411991a8246fa402a40fcf873ee59383592af8abb3b55d5db5b7ea15cc73cac8a65c068ce2b4699facc36f06c1a05911b077c9dcd82fac5a51d221f746a5c50fa21e30f6fefc6cae3b64c95e27cfdde100c943fa6feee5a4ae5b1c9ea02b2bb808c8961a8574d849b0638874a86cc4fbf14550dc10d910ccdb3156a73070380c5e186c763099834e3ba50e7cb356b319d725756a439e2509c9b5f0ad82104092c4c30,
    0x7d68a92d915294f2e3c83aa0e33b7d4692ec6c57f3aabd216561a2435b80ef24ee40a4d1c72ab67b71a389532e1be6eb9ceec2522e17c419be71778795defc886763d4b0e0e333545a600daebfeeb35f21668b9e0adcc1c910598af16b265be1adbe9f9a701d6fbb317532eafa75cc2e72b7a7bbd1cd8da6a34c673e6ad908d935344956e0c9fb5eb388e2480e143a0381ae3aa73e8305c93ec515cc4ad3f46719a9c4b09174ac2,
    0x129bd9a498242934325156156286836070a4c2492fe084ae539cb977e85a96459250196494a42bb455da3e422770e258141d9816296bd59e4f91ec3d8480038a8bfaa67657d64c9cddad31d92a555a7c2dd0b4217dc0726602c682154406da38a424aaeaee6e375f6a264b20d99f26f04205aa6f2ce67a52b72e5d50ac864d762d6f10959b75df89ccc7cd3ae014d1e1f5da0f665b6c0c472a3decba20f803f5532d5f2d3a057304aff9f61376bf3bb648,
    0x299394a5173611d0cec7e953c0c1d13b509045a30cae95abc144e9faa33b4b321cda27fd07dee6b9471e81ca74c07fdd91bf1ec68a8c50a4c2efd67adcc0248b9b70f7c9210c4c9a2096f52adc0ce8ac805124d7bf0522b19f3b7bc414ef3487fa88dd651b2da5e429c403ee11aafdd9bb44f1040b744b607f5c88d9db33bc73226850365c99ed64323d7d84190d1f56dd02d516ab9f808bac9e9069395a6af536361f99d42715cf0d6c5c1945538935dd6067b73a988b66f882,
    0x66032c0939ee3c0a718df5130a0bddee15f7c999a5b57087686b8a3f0e95d02462bcf555c505d10bff9a306183daf580b1b7ecf6a07f8530946efe96a00902333322af28dbcfbd4d1e1c0c5b1f542be63903bc36b8f003865a4c7e93bed810bc147fedb941b6d3516c071a65aed1cc67aa31d331c4b2637b4211d03eaada382185b825c6e74e1b2456f80c1d9403fb67165df3e8e471d1936f8784d0a5e520b082aa3e] (by decide +kernel),
   curved gateData153.1 gateData153.2 [0x9f09cf6b179b494d9f4306c1a96f73f23b6163a9bff25768049d9ded2de7bc7419bf70562255771559fe8befe9c98fa14e9a3ca6c14a701d65d2aa0cf6d66dfa45dc23fbc75844dd5a8fa2f773c672b99be76843a5d29f7bb931403995bb8755ca858e68d5eeabd3bb649e24b4f302ef50ebca2dacc1d3b0aca,
    0xa8162a617279a67f9500238fc0b92601cadd6325be372351785f364d37e751dadcf600080f5d6fb64d119b8ada98eed6285f15d539327eb9374bec337210e0b2620c432927b318bba9f922d1395a31594e2f4ee0718c818ae5055d67f159354ef6f980915bdb051215e917b39ed23b10a69728d04f2d9921d1c07cf7810f391f7f8b1485dd8a5c9799ca9f48d24eb2448,
    0x2606aedc899d46e74a61bbd4cd6f3d4ef28e2785d4c189c23fe5bada37c6a58914baf5d254ab93a9d4c496895335a04c960f94c75e4da45743829dbdda4292a106df42720aa7f526b91c1d83d3b14b794e20b2e1318ded17242285c59e597e7a077abe349e82ac71d37bd029474651a226871341c63e576d85e66e5e66a63a59ea0e9af91e16c0dfbb9a023dfd27b9174e87141b85f35184fd12,
    0x6e11644da982aa108c57c804a8d0a7513608cc87e09a0be41c68547e831b291a561cc4ed8553b05e5f1460568aa6f7eb2d694e47a0b9f140ad7c5c813a492129c09a3d4f138e65ab81b656cbd54a3aecee15f96239a1102139f9c86667ec2dc818bd10709814749d873ba754bb8463d89f8406f64ba4d33de1291fa5e737c60d15639a6720ae955f8df13d878dd522817338cd830465bc073e230354c4ff747c51b20c,
    0x155d3c0cf503a81ec111a492989fc486e961ce83ac808f6d3e1796635b9609140e4639ad8773ae8bc59c6f0049188fb3fb5e51566347e427f2af22c27db22ef3ca41b6695ce813b8ad5a3c3d6ca8c86f99c35a8f5a54b48da63a35bed6741c3397c50d89e1f8d183a2d005596] (by decide +kernel),
   curved gateData152.1 gateData152.2 [0x48483a99342d5fb46b6c1a5e47fa4c35cd0b7b53403e9f047b58e501dd631435c48426715f80d21fdbfa44839a2c83aef49e94b3e7f60a1cddc739e8f7c2d023f66e647bded1330dd4bd1f810647a196fa28f1cc63c00ec7cf88e7c7a4bee1752671332f5874c1099be54e0cf391fa6f0748bf49a70e248e359c986965d6b5ea40269b35e287afd6,
    0x46e32d250013d25140ec4d06ecd2858a1d8988e41b76e5c993d15ff3fcf5984456b2986aa17d50b982d26f448e5d813e20f2b17aa4f1a936e995069bddc7ed90e21c7485de1d65127f19e4f65379ed5062654971dc9423fa59179ea5236e8c7c17232b8c0ee4b533cbe2d731cc2fef4e4d2b4577ceeb79d984a1be6bde137ce67e6f2d29afaf104c9192d0786a1bb8c48da6362f6245c260428da5ef2214,
    0x1d9dd5ec00178274dacd04f21684ffb72b9823ccf46655e3fc1e270e59c3ae926327109708e12506d224a1db78efc874d2471170a51646e1893a500b17b479f61c762a8e5ea0ade89b3e83bae2ab5957e1b803fabd66af5a6c9be970fc60de6e6a8f3b207ae9c71298dfe588fc46f2e8dd9e2a2e55568d3210b43e9c4ad8348e7f297309e3eae4dd2cede36823a3ed0904294107d3dec6d5013f81b88e9d4bd0e04f9c,
    0x42ed9060ce5035d0408c5f39467783c5fcb6f1b12dea11871af0483949b1a57fc4781963ff9f64e1eccf9cdf021aa01f00890176d0f8faac82a8969903e81760f82eb725c345599936bfaaf9be11a2471b8b64e9313f99208bcb9366f7a0cf0edcc9a01ee334fc837bf74b50598fa391782d74a8125dcf9da500cca95d25eb006bca17ccf6328e5ac28e4a99bd63cd77fc69dd774a995c79cf5299f99aebe42244c473d04edf666,
    0x78a25cabd321ff44771914b267b3d6825a31f7bfd205a6c272dd06edccd3c809be43ce8666c370fcc024b76e5b3b63660939641afb8666c7c79abc9b29d0fa0f73cd7f457332cdc6644c8829ebb00166a6119f782fa5ae92ef1a2679db8093ebb707145a124722367a3f256fb2c95cc96b8fc1f6278521f7ed5cbdbd169b13295a14adb2733c411fd57a4abfea36814a501aa5395f4be8ba7114d684b605fab9abcc7cbe755a89629005784e,
    0x2ed4ba4409ea94916a487e366a221ea12bfbeb3d04f61440834a869cc9bf09cb8a6ca0f355df26a05476b5d736d0a3ae2c84c8cb7affc13c5c94ca756a63a3481a0b5c2e1dc188f8317c6c2cd8b8b3431cb24818659b0217bf388578cd08d5ddc2b107cb4964f2ac8f49413be77da47dba7a8a617eb60823d2210e8df9612bfa9db9f42c6f26f9a16210b1ea7fa73abc63dfa182e37dbaf6758ee3a1d3f02] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch143:TileBundle
    (Certified 69 77 (cell 50000003840640))
    (Certified 69 77 (cell 100004003840512))
    (Certified 69 77 (cell 100000005120768))
    (Certified 69 77 (cell 100000010241024)) :=
  ⟨curved gateData152.1 gateData152.2 [0x2c036e7882a2dbf78a04affc03d1f1e77d1fcb3c0276a038d1fa91ce7ec1fd41a5762afdbbcc7d8efca59661642fababe0f3b564ad3cbddb34a68f4406b83f48055fe912306385e2fdd439b0f74f8ac63af512e95640b65393c23b9ab4161e53f526184732780c5c6ac381b17c05b1ac29d0660833ce4c82b93d39bffc74298bd72d962,
    0x9206ee85653c8b4f4a4aeae09de8b0e571f5d5ab10c8c710b0bfd4fd9277b944190c1a51447518d005ee48129dc9fd408044450225be698a9e40f131c536b171fa56130716ccf387652e0213ee8160cef24870a62fdb24eecc7fa78d4f6f4d6fd58ac14987184644eea01463246c8d5d08a330f06f238c1d5d21727f9149dc6b4c8190229bdbc1d2be2a3c222b9e9a9a68,
    0x149d09d697d68ef1d394053ebc7ebe27e02ece03db75c402e80f8d8bebd7cee601546c1c64125b7b6a0db3a1dc8c75c180010106d5c65c5dfca7697ac8fe29a48fc10fed5cc762a02fe2d21bad759d3e7f53c646050e60a8e4d0e94c6b5cb0570553eed5ab3ff69342a9db79645964382e50b3b3f3b487296542e2e86bc212d82bca2eae1c74e459856af1db4c8630f26eea5fa8241ff5a06cb2a,
    0x7662d7add598426a9be050f63806f760bf526379794438e9f6d76425bf846669797366fa2e8355ea286f147400656e344d5a8326018e2804c46d10a405efdf1cf2dd995e5a91edb9bcc5b02483e259c4a10c65609188dbb1267364787cb89cba2fb2f57d751378cb37a4231257a7430486cb94ab3678bc1578e08bf7239bf7ba7fdea7c0dfac1878429692a24f38077c4bfeabf291cc176a2ade7a9636e8,
    0x1c9ccc78ac84542abd78ebeea92031ae493eab9ebcff20c505a8e89dbc5dc184f82703e78d7cbdab845aecd50cfcd76d92db0919c71d49b19b8c5c2366dd0dcf420cc3b15063a683d9b690903e759f368d2b00b637aaf484623ecc5a673f6f3a132b7cd21d4c7a32738cc9c5aad6b57e3bafc0356b8fd17a7ef9c1195386bbd32931694ab474370a1e340f6e4ec8ec3f8b3c85250053c8869426db75fab3ee4d1f0de0,
    0xcb778a13d0b03632a7a706674d38a6a9a00a282fe4213fa06baaf2127ff1886d37c1b400ef62d6cec0ee00b8aa4c563f237a6b726444babe79c7e5d4ce189da73e599ae96d53d100aaf9ce12a1eeebfea7794369ff4a217e3d31da4603ef10480defbf1bba6f4c2c4a8feb7716ba8b5ca96572a0e6] (by decide +kernel),
   curved gateData153.1 gateData153.2 [0x2c4cdc00628c9bfa1dfed7b5ffd024e6eb49886e522b2185c2a5d3dd7393a9c8219417d184b02fe423dccfe145ffbf07ccdd4b99919fb73269a85cd4b51a436e9cddb84666c061641de6f8d8f24029fccea4e32f3978fe8298cbd8ef098495776ae3fead05433c4dd552100bd348dcb79477d1ef2518e3bad00a1bd2cd8d6db4c83e46a,
    0x93b11f9a768f255ba2a2ac58c2302a8df79e6202496cd1a9b3b9833d9bc269cea6afe6cbfb6f4bea831bf750539b7062503d3aebd668a3bbee9632fafb58b1fba68db7e814fecd0f927f165eb037852e481fdc1bde610f4cf563c58a211f82847049c7c561e8c389bfe884e61de226fe9862bf2a7f1a7cebc624798ebb17608e17339c5ea4b8831f81d1bab4ae17dd8744,
    0x54b7938beab455b1c81020afbdede3926e7d3444bc39b0399e5ee5f382ea354c8db3313039e05e5a6db86b5fbe7278114a7de68d80ec3408971bf7f9dae4dfd0341a11ee33c4d3eee41e4d468d07c0e348eea052a2bc0b852c0e9bae6a8d3c72c2d94c9dc85b4325b58b63c9df11dad85576f9fdda6f5ba5619263e3d35a752ec08ab4df9caefcde4246b6120a0dbc9fb94a0954,
    0x13e438311e5c55f4ecff85b6149c8d4a1dd5ff85cbe0bf79e591dd04c842d21c3cee86c72faeea2d1f886cb28ab352adddbb296a471fd76de5f42de18b8c4050dae0759ded855c598d7929431651a52aab5147e1d37ab145152f84d72c3e46441170ab6c373a6a788e9faba9b164b93515334dcef007664f05a6bb42c1bec8da12f5483c7fc60529863efa02867094c34c0def63579fe0713703f9b2035a0,
    0x131f07e5b80fdc55a5dca09c0867697f656f76003c9da3e4087c22045a8b592c407c221228b019fe25d77a7160981ffcc1ee078580180d9907e06ed2d60529c87b756802ea9126f410d961a0c9f7182e9b65cf2cb5501b1d738d4d2cd5ace5a6c081f72df397baadb782baa1b8ea1d6c286f55904a343c09e7f51330deefbb78d2cc0d425f55ace8ccef6edf374087b303e569ffd6a] (by decide +kernel),
   curved gateData153.1 gateData153.2 [0x3838e5b00a84f164ebae3a26243f4a13528758c22db849665f09067dc322e7c797261c9f305456d495ed9d17a6ebf88326052f9ab8b282ea2e03d7be405207220a01ff7a33c37069feaec736e9e0c8b48fc5a5056402587e06283cf57bd6c7c2fabc399c44b19180ddcb20f079d56a0e90c1b5a8d5961f3af913decb55990c178ef2f995a395c9c2,
    0x7f88be74c9df68c8d3bfc7ad7a28213a11180a47e718244dea5bf420bdb7756124d982ce38455392f1948f87e0f3932c254e433829683c409a0bb67f1165485b8b669e9beedb23f9f40f8f8a3131498cc8335821b1cd5f2a1a13abc9608745e2768ac6cf5a59fc2819ee6fb0723e406e0c4e05ea0aeb2bbb876338480a8563a9675f3e812e44aa4715a49812b231543e62,
    0x88a8eeb5ddb18ec7a8237df3aa796c5025ddc86494f2e4911fdc16f5796d48707a0fa1d70ad94246bb081ca645b8ec9f99ab408c97219be8c5239d11b7e8fb6a6e690bb08863fb37ae3bc4ec58a4982fd60724e38176e22cd214bbfb7299f5b2672a131916b410df01487c879f2431f481faf282e7428e3642f9bca8414e62dd2b70404598bd0b9b97c6f211276b8e16a2,
    0x1394eadad5c29dca6c4738fc7a0e09d55fecd9d6cfe5543c5f3084529cc8a326b876ab2b28b9fa28275b0e7e398b1a471964a669e5835aaafa31f55abce68551867371942d70532a2dbcaeef4c7479c113eeefed75d81c776a897bcaad84ced6ab49d1db28550ce653a3d1202c8c2a3051d57922dfa85d9f7b415360f0d1751be2a8fa30a0d58fad17c6a20e713ce681f1bb049132b9677dcbb52,
    0x1e7cacfeb00d5434684021a7eeb6a01293983fc1645d11801a250045bc7926f1cacb340da163d5a4e5832dddcd3ba1341fb6c5dd4782a42328493309fc05493c2809a70287a12fed9d9e30a47bdb1c77a90bdefb5d377b45fd23775ca5b1937ffff0c343a4251bf4cb40f2a147018ba21acf5e9fff6eeb5bc46ca081f2fdbdbb8993f0113bbd0062071c1f16bfeea5f8a7c75e61264a94a4115451e6e75538,
    0xfa2b832b613f5a18b28fe442a99b37c3afc5c321d8f030c9776092bea86163d4486701b44ad3358b8541c0c73ec4e255ecf2c43d8d23dc344c91ab965e3727be9f5113f35141276ae7d1eed5b5d0f5b2744d2307432f5c7007ef0ce982b685cfd8cbee264eacfd086538206fe8700f4945c09b17225c3d3ab90f359869a393d6b0bae2972cd9311633a7339a5bc5c61d30fc62952ced4cccbc30d5306bd62011ad5e0,
    0x92f5abcdc10f2e5993ead4884b19e7afa8d48a18a3db45802e692e1126bfbd3ffeecdbcaa1d2c4be6bd708a494ecffa52e2e0b1273fde7ec491df47894695b423abde479c1433ec7715c94dbd1e421c08489d7c9f732687c345577559c546878012c183e76fce3cf3bc905a6db3bc8ab6adb8d386e] (by decide +kernel),
   curved gateData153.1 gateData153.2 [0xe95251d739ae531e8eb3e22acc637f3ea478251269c6878f507070783fe7cfad747332e9bd2a4cc2c2a48cf64ddc4ac87cf11c414f97c88c8dd1bf05dcab4b64c52ae231cc8bcb6904568942b3eec04469a494ab5a6f6dfcefc2465a843b63ce88ba9638806511a931950f1ef621cc79cf8589404f019c6b1c8ce21f3e445c14444eccf6c4da24456354f98ebcc90fde0e5130c7e342a99e151c,
    0x177787e22e609088ae09c271dcd2c79a59a5eef72c15a9fbdb11067ce6c1ab775e55cfc2ba4b458bc1f4bee2a105dd7712a76e5e8a9d04c3b95da880e676706ed57a22fb51adb3db4e1dc82e7a5bd2fc0e846450b4de266a40f3dfc46208167ed76eb27fb2b491ed388fc2376144c3f3e05846bd298dfbd3d66c50ffd8d1501392326db1edce60212dc411d85cfd89ec0ab302c6d5efd3b736e0e8c74ae110,
    0x115670699a7dd25a5079035182d2abe88fc90ef0c3523d3b44da8b4171082d9b6451ece78c0650694d809055caf539aff637fb720203a7d999640105037dbd274414a0fd086eb2fbb3c9fb711876c8e85f4164eb0e06be05f4f6407671826188bbcab9d34ffdcfccbe8b65fdd63707be7b7670508b8319cd42f72f083e7ccccad5aea21dfcceeb3a6f02a6614442f894669117e4eaa2c9e74fbe6,
    0x13672766a6e4788c22d4906ecd040cba9b676a1f7f879cc0bbc8aa5e921042cb98d4bc968b2b4c11b88b2cab32afdb564c90a799a7d3b0b72f48942c5428a52191ae3fad8b2cfe287294aaa84f435287088e73ae0da3a74469e6766cdfcb9edd642649505ca7168fc035a447cd145b5b5fed23d03abb8507bf304528973e483f14f0df68e3d9e466cdf8d4ab59198a0f748f1338c4c5d7cc39a58,
    0x7b66345944103dbbb3e9c3fbeba42b85123868e2d833625995bccea154f27c3de2b906030bfde90c6520deea7b424e8e2a49797e9e9ded3ee4d44c9b7f92cb53bb9faed58b64b39d2dceee63da6beb50eba48f9e9fd9d89e8ce8b876159787ad29f0818e6bba3f0f3d65e55e2] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch144:TileBundle
    (Certified 69 77 (cell 100000020482048))
    (Certified 69 77 (cell 155008001280000))
    (Certified 69 77 (cell 155008002560256))
    (Certified 69 77 (cell 210012402560000)) :=
  ⟨curved gateData153.1 gateData153.2 [0x16f60f283badee84e06fcee9913b796ab1218e735fa829e1c3f6f6b4fe85710a227a484c052a13bce7a157be9f62185c4317aca298f2cf6e197033d7d94c03a2a2150858516fd49caa433c53d4dfba3b9192c7833db1624d6b423d4874852b2b9bcb7657c087e48f3f865e092c58574546e358391e3da06575d67c20735e26,
    0x3a8854409198e8467ec331b1eec0ec2169517578c78c65d87e45f1e3c7e92009e8294fe6fcdd479199e9611a9629230cce7853970fcad5b92a3344a2abb8f72f44e707e] (by decide +kernel),
   curved gateData154.1 gateData154.2 [0x158135dd91b7edab4916fdc6c2e887f22045579b588c60f11ea7851575a5cae6c808a33c08a46b4e0d1de27c13a1d58d75b7a76087284064616417380072eb1e664c68a990ee56e7fab150832156436734d9dcf79378256d39c187f5b12a12a985d4d74c2b5c865a,
    0xa7d2a69fb1caaab11f6dbeed391e6330de2f3dc23af4216aa7262fd171147d1af4cda79805ec6728cd9ec8dcd9f137728aff9efa82824a4171ce10b5a1dadbf4c37ae4da008cfce8b66131a1bd692d71ef836985c058939dfe4a] (by decide +kernel),
   curved gateData154.1 gateData154.2 [0x1d927e2c89d95d0a44d71e5d30229c4213f868f5e3242828505670e5c0797ec27c9f2b2bdae07bfa6a2d527478168c695278781e6823e9fe6e42f451595e3be921548a5da391a5e2d5066854a8b12646335dc5094d629d96deaaf1ebe4da0343bc34bac9374ed127584216151b13585cbe3314fdf16347f5a423d1191f866c8d2128a6,
    0x3b50e2dfa6f3beb142ed81b944551a4be33f628feea379c89a152568d78cf0d9c8ed5b47fd3fd674283cc675a5328f6a58859e2f12ad4a3d754ed258c3ec9db296cc301ca926d4e7c1714cd491f6ca5a2fd9704999b82222a374301a254d9afe24679b4f6880e2589d34c112322583aa05e7bd941c07958516c2274f04a4992ef44d57c5e96d65ffb87e190e14ff986c3e25,
    0x189646d93a6e4ebffe040c6e203d5e16c953ff0865af1f7615eafe5eb4228273b5996c190692c79a411f2e0897b0f2f8c55e2398a576da5fa099e730fb7078c6db63fa5d5e30f58e77c0af337dc10c3fd6fb317b1ed8973ac30d326a922adb3d00fbdc8b43512ac1ceb29c31b068f287a56c5fb0220cf8e0ad5f5cffbcc8ff2e5f62010e49147ad7e3757d31f3c840cfe2] (by decide +kernel),
   curved gateData155.1 gateData155.2 [0x3014d7912c375b7ec2d94a9be70de3728a860fc0085cc07d3474bb385bd510bb8ce0286d4a87b387947133a64bb6b9e78d6f20128d6906721915ea15972641285e6cb224b5ab632b20e4ec664ba9317fbc19026701375df98380ac9ef21d35356ab9a7b02a403ffef1baacab3c6ebc899daf012c166d74e546e648cbea3069b1fd4192df702c5a0,
    0x3246e6da838c4c1d8002e38f0368d575546328076364d4a265baa43afb95c80df80d3cc1bc5b3324df4680c466533d8859d0e898abfeeb91da2b15105c58cd3fa59ffed84f3aff5ef4484e1d255de7b232354fd5810ffb539a3c2ccc5ac102d83bba7ce62db75cbbac02a99053cc8a3acb785af299816a499d547d9a52752333a4a934bd597bbb30a73badc9dc3,
    0x3d09858a9a2de360d6478fd4d89cedd51018a2c86dfee28dbdd7274d75bead26eba00bc158dbc8feda406804ba2acf588fd5619d581c4a4d1152169a145f2ec25e244a0577116d521eb0f998cc7ffeded20d1432ae6a8c6e9cbbdf81c64cff0a099f2d2e4ed84ee1f37d3506e9603b926d04857e9de] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch145:TileBundle
    (Certified 69 77 (cell 210008005120512))
    (Certified 69 77 (cell 320016802560000))
    (Certified 69 77 (cell 320016805120512))
    (Certified 69 77 (cell 320008010241024)) :=
  ⟨curved gateData155.1 gateData155.2 [0x52e9071fb9fd5990002cf07460db9b5ef8e83707186c01d89a8c1a5ba50f4c36fe99c64766f29ed62b110cfbe01a44c78474854bf06b75cb955714c8a423c8c38ff16221c624e6ae1f7bcc36ea6e0ba79969ad6ef49da4e05c1f424397fe8f7dc27d478dcef470a06d2d0c31abfc144870ad0837844f17b92c8e43f8f7c165e7c6fbcf93ccc8298e6d6001794,
    0x81dc88b6b1afc0505d9302cc03c7d7465170ebf4eb4239bfdf9317b46f59ca967478012cd5a5288dcdbedb53758d7033371b09d3261b514b291791d9389e7f0178a784b1af08587c27ca98d89ba884e2b3255676fe6adbdb229eaa8bf333d607adc6b2892c699af0fae7d891e2e1b989a27d530728336efd17c3a2d64cf4ad36d32b06ed9004937c0d793c23c005bf1bc8,
    0xcf8483f80dd4ca60a363c71423904253d44e06b2ee1853cd3b380a4fa141a697ced63f4d5432b684de14fb28d72c2aec3a0e9385a97c063acb59bed27740f762db84cdb720dd0272804851f42ad9fdd5ccafdb4ef322758a628f390dbf47e3f2f171fcdc8066a26d07ec3c391cd4fc9839cda731ad4017a80424e94a94bb9f64e8698f6eebeee2ccc4707986c2f5590b2f7878a45f0,
    0xe60b036c90f8ff3ea63bf7de64e6dd858c971e4ce3c51cceee41ddb3867608baf46919cc3597c0140222d1a27086bb82f3210689e605e2f438132ec78a642159144ccffa25a31716c2f9c7b4f43b38fb54a6342533f66321f40f629b767d018457b5b8a0e53137f2e742465d242624f17f9c785213bd3cb4360a947433be6a4d3c5befd6aa31dfc9a18762ee592db481ebf1485f3de,
    0xae065a6800e40ee4aac447bf88fa93425504390c6d1e21f5e3d3b4cedbc885d16c55c41dab1d6cd223622d9dc13229e8055a8e2d8e4e32167101815aaef6a548869a834e5dc802a62bb290edde7f67d7d6e55c860724ec4c10b5ffc0668f3dbe3dfc3ef45eacecdb4dfdad558cc259b99a891eeaad97646942927edfc9c728b7ef7540436bdb253f0b8c4db2c2d443f5beba7f3028,
    0x88e206d1c42b06c5f4da3de2231b72a22c07073e15c5052afb7211e9d5a1ba9dac501cfdf016589b79ad473b78a82a2abd0771bc00d88fa6b76f84251c4982ef96874d29a505ae8be51c762366d76a38abf428829f93283552f85a5ad0927f6bb76c59d908aeee6] (by decide +kernel),
   curved gateData156.1 gateData156.2 [0x352db5007c40f3f740a9265ca532ade9fbafa3ece86d3eb37e9d2bcb93c7008e304045c6716c273b0ae65170bc69a5ba778fc9117df5255d895a6249d580a05fac7040c35cc3dbf0d1495a89fc3fe95f05ef92650edb4b5a0909a0385b63cebd0a4b9f1c65cb86f78509d34d5fe81a956a5827a4327dc35b50af6db196ca5cb67b96a0fb389a6ee,
    0x4ad812015b36f3400c96891c517a481425b32209f569aa352d4fac158846f0440c1b8755649b6b760f7641ede5ece21322a8d36c9db4631516e3156c3e0a49f4c7981f8bb8eb5c36325469904a51697caf2087a4e708565cd2e638080783d58b42179a1ee8a737d6d07b93efc2c297669e88d2cd93f00054311bbdbf1a3a191a9d64bebc55b9821acc855cd80e639e2c40d3,
    0x6039ee54f3b4cf1aa6378952a566104cfd14fef4dcdf1a252e1cf84f1cd9f1682fa0828a67d16b3417e1eadba65a677bf57df31e1a8a7ce07e6c1bcb6922626f0b9b7696d2a1fd9831e1052bb0bcd59cb70d3a49de468bfc7e394ada34ca88e683968f031a8b2f9b87e31c2c1f046140eb0769288902d808f0ea] (by decide +kernel),
   curved gateData156.1 gateData156.2 [0x18c69fda4254f859e4ede331d300ef3c6b3f4ef65596b4ee9ebd3e124faaeb80b949c251a2353ea4463f345414aa27109327956f3d1b4d6fe389e0f55cc2f2b9f840b5c83680f4b586b38b9cdd5400c94d11c9ea58878e5b46ac7a6e88eac68a25abe0518543e2280679da6d81fc1f141d79f90569ec8ec9bf3e91ce5b3d081233100d82021a31adf6ff2302bd69749210f312a49f698619ba088abf1ce518,
    0x1a9273417f5bb75a711e408b78c6f7d21c2ab0e7584cd8d7e89fb04dac9e4fd5331c9bd09a06601941b5501e8630f56d2209b9d785d84f9b22e1cffbb4367c47ff7c529eb7e86252141579ff1df31133bed5d013cc3d2c88704d76a4114a6f08efe74924af6b5912a48ade86f55544a24dacf43a99d2c9fa96c0b77fad7cd8de0ea2fd87d7f049da426a42e76044c5d700f7dd605ee6341735c004669d3f34,
    0x1d1802a17dce252d0e395fb349f549f0506044bd21aa825670690c04d640b9be075f8c56faee5465522f17e76cf1f478d2dc7e17a3f2a4e12830372a510982c44c29a2622f26947d3e7d5c05f98de292bcf2378d7e158dad5ff3d295106cdc75da262e98dd74e4de3686b00819007713bfeed2e4011038cba8893f5828d27c06a2e2785566a8dbdcc44eb8bbc14d550d13c696a1298680d2b0e3159dbb48d6,
    0xd4a0563a9102a9e5000290189002ccb69301cc9366e78f7e5466cda0b3a57cfce5062229be19bac66e6819e11155eb21775a87f93c1ddcecf49c80af31d7a03fb7c77e439973b42c09ea9d911c9ff0d2b0583b7a065bcfff45933945909292bffdeb0b8d70d3a12f3513f61289f95a23029a22d732961b0303ffd5b7e0f282ffc97849102c2bbc4870cbf76ce0b4aa37c2355f05a32b1bf0774,
    0x34e648bd8ebc9a3b25eb32f1962c9e3851f3eca8ec459368648e212aebb47c22fc6e8be82a8a6311eebdc86b7f2a31cb1cca573c03c45d8ae54c86c89519d5edd711425081977aa3dfb5584e44ae8a4c5dd918d85e60c98bf8d2] (by decide +kernel),
   curved gateData156.1 gateData156.2 [0x991f62d198e372bca46cb666fa5de97f166b7b9536a1d4ef8273f3f9e951142646cc2d563d0e185ae19a88bc3fb368c2ddf0263b958df2e0487b16574dc6b1fda8d8d5a4dcbd0baec5f8b8e63e4b6933f90113d7ee7c688f7d34791721469839194ee0f6d6ea8088227a38087cae77a4369d34967c9dbdaa75d64998effa382c2a683f1bc7dd340101dbeff96d2c0ffe580b8cd5f6e,
    0xebb22e4951f2b9575246023c7d9e965b7845a3fc6240174e16aeaf960003b57ebad7cb6fd60d4e9b5cf09f6fe71083c5082b6309cb4f8f755d750058669209c89f4b07b35a948fad1ddeb21af6eef79faa341111da80b97fef629fdcb89baabd49b6eb8050ab68a59138e160143475b0b0b31a40caa2e3d3eec033ac9142d92a6d8f34e2186e05a4c4c2ee157bf643054e853b1d798f1293dff8,
    0xfe9fbf5b030ae190ce05a24b1b689ae7e9bc0dfd218e11646b173bd0b4c768424e02bd743dc1cbb24d81ce11af70a511f734d39bf34cce66a8ee4a490c5762d97515c194198478594ef2c01432071f71870f3f65ab95da1b9134caf5182369912cafb9940734c004d78355d874b465c1eeeaa9c1dfd20e03f126d1ee4cf373a1350e229f137e9ca27c10abd66992f17119d136b526d90d6f29b0,
    0xb9c2dcdd274b67badfd9b3e9e2cb4a058e525a07714f3e91b05535daa1eecca180bd3d7c909f10bffeddad217e1f5136988009a8f79f4b36913d2cc3734838596480dbb35d5da7061819e7571f73b3a75bbb37e7e4a16735df42359475c45c0665cef279696a84b3f6a567558e999a251b05187d982a4d08c3439cdcc7506bc8cb5e6802ee4441aecf690f85242b041f7b2be5783a2,
    0x8ad5b8c8a4f482be6177cf7cf94b028cadac06ddca72bc0a79409d517e6262b2ce42245ff84415a8ffdfbc5906fea4d3a6f725590d05c2a6d7a0c12d386ce1908c028c80550fe4a853fa0b52af12a96d20e0c84e739364d60216e63d48aa1fada37ac16b5716b9c4f1d0a4eff71aead7604c279fab3e3f3583ebcb62fbfd451a5fff0977b76c97242709efe8982897f6fc,
    0x9c8041d9cd9d372e63a8dde955c6432bfb3ce5875038e9fc61b1328c6df9f85cffb732b31db039684b7cb50c5844dc3c6d0cd8db98f1799824d1e6b42b1fd8636b16fbac01afdcb4592d0cd240406806d206d01432740af25d53fbf90610646a5170ab05f9116c87a5a2fb0277c5f1c0819a49316b43a87f111e7254d50802aa0e54c813e1e4cc5e9a9bae9be7102fb004,
    0x425a863e67b6e565350bd7500394cde900e66adde20b1dfb44f59e6c8a59f595413c3733c0255ebdaa309bd28d84c714e932d045655fa5e4b0526ad4ab76758db7bdc48eacb904266eaca3c42b8ddca3e41f80abe775a8ca4ff70ca3f5acf2d393e99fd03d5eba6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch146:TileBundle
    (Certified 69 77 (cell 320008020482048))
    (Certified 69 77 (cell 500025605120000))
    (Certified 69 77 (cell 680040005120000))
    (Certified 69 77 (cell 500025607681024)) :=
  ⟨curved gateData156.1 gateData156.2 [0x32387cb725ac4eea50685d1014aac9c570280b0eb92233cb6fb98a5d25f6339bda28c9b132aa0f41fe68f0e1dd6581979f26abf253e72cb347ee0613b3f47dfafb2d484f16f4eae2aac364fdcf07c7a766cef5910113454032ce46087f0495966114686778a07fb8c1b4fe35dab91fab8366e559042f6274098d4aa0492289baed307c61a67652c4,
    0xfb8fdee25e8e43b38866634ac31362eceb4a9b6f72d6e18a03b830575141ad78c708044f2cdcd22c6228c6f8d10ac45697a494ad7ea17344fbfb23e06f7623f6cc304c4afa8bd3625c85c6cdec91b93d9dc2632f636] (by decide +kernel),
   curved gateData157.1 gateData157.2 [0xf108891cad771730c8b62445ed5d4ae42027492fd7b9447d894f12e091ca1c0fe9c3f20ea6ce5c8ce9099672d518bdc72a6f08fe6b0acf178e4c8dacbc1e1bb621f7808007bab686707417c65ac9e64557978cdf92ed8cd1407b8cda9ac1117f2794eb328764aa0313f626558292aa009cac35e2b286e403c8b25a05fbcc37004263cb14c2327fd986ec962480d9c13464cae518216f5c68eee9cf299f3bfff628f6331f77c03d6ce06ddfa2904bccb30a282f98dfe4fe37377e,
    0x1633610458e41b8c32a8ed9334a509bcfe755bf607e6befc1d6cc5e2642006d309d3581d0ffb8968c578ea91e0ac986ffa103674f0019e2581934706801a5fbf5173f62222e61574dcc852533ac9d63518546b10454aac03d16989a2be9c351c50cb01899d3274cc80f7cf8df2fc99325af99e941dcd5579fe9eea00b373c0ff5b5f984c0af5f61efd80ace86974ab6ba857c42fec5173639a88afbc81c210546bbf1e54f2c75dcda0d8e50c9230f3fe3d9b9f4540fb48c5cd8b9015ed905e,
    0x167ca8d4193fb17f275360be0646499870e1804ac38005accc03091fdfa6c53e7f344e2146d25c982b611602f00cf40a2c1f6d31a5004c6badc00c84cbcad63053e6791fa284453dcb703327133d75269942367653d9823dd505108273b1c5ccdf254cfcca3a148be107a1127049aa66d91d190ee664933c8efb575193c32caa87a9b347c8875dd367143453d3f1b509f4915b8d1b42ebc3b02ded7ebdcb345c1fa7bb78285cda8221002381759af1bf3842050a3fa47b863a60496338c022,
    0xfcee26060b7a6d3051a3765e43034d8507ba6b6b8b5628ecd2f840701dca3d32571688b6a109d3b3deb59e44d9ea5e531ea69a1632bccba80f5d69085d35a952e7bebda4c9ae523857c61d3f71006b53e43f18aca4c69490bc9eed2263610efdf4780b28efc6d6a904f92e25289cec5da51d187b574722cd5507039e9cfa2db7b82d011c09d73f691a65984e5fc0144ae34af24b885f14fa6fefa7de1a6f27ef88f20fd6d97a6784c54b7b5db4b693bd33a9e21debfd9b7b1acc,
    0x7a3a3da7b6d7a13b6b7efd748781e42b0f1aa0627c6b2cfb65bb3ec5650b8d7e4efaf357667e0cf9680d25af8392fda0050f1584f98243858631adbda22ab20f0bf4b557cd25940cc988a70870b7fe16117a2fbaa33644a268e18cd61c8f51878b8edf385eb58ce816614b7bff16b6f97d628e3da1e74cf2158c58fbeb6d52b58fd0b673d23599e9987302dde34618afa0db25813196d8aed88e39cd1c86f58e1d32bb1dd973dbb33dffea69ee083eb6b8,
    0x57722c6cb965de1e5d2af502d8da8042812a48c8742e8a521535a68de78daedb642a858cdfd736b338190548b910f6ac75d7cc298ee35d6eaf371f29a4730021c70e3f9eeb4637b137603971dde41106b0924e27860fff6c6cf058f8f40f76f076647750a4ac7bed29b9290583b4905d243d50d5f3d3c436a444d420cb4ef18369b9f214b2a394bb0654b805f16b71852e6c39ffb72b3547d825dedcd3939ccbf0085e5a5df5790d639d96286,
    0x3f8bf1906c7988e0f7026a0df797855d86313612a28c808d5e048011dfb9cb3508a4ea520a9dea6583cce35ac6ef7eaeb95531f5cc0444ab92ef5f0d08f8bcb4d9f58e0b1e7668e4144fd085976e7f198d602eb2008f2a48fdc752f6c63257c26b054d396fb7030799899a4800e608223737bf32558a312c1411fb6d45a29592ffec3a99b6e06e112f4625fe4e2f2122c64176b60a73f2c9103cf0977345adb3d0b0c20a32663b92,
    0xfa7e8f9bcf0a54808f1e40a53c92166f8afeb53edf85f252a9d6a565887e71023d624e719a42305c48b0ce7d0390b823106b0227da3be4ade7c011835562bf846560aaf8d227ed341028199fccee6d0d392cde27b8e81f81dc597075a57496ef78545d9464e1018b8937d3d1b44dae3c5f9c4c93632ab4b3d0c15ee5edda3f1263eba3e256d1d68021b0cbc28de3d2f1f74110104fe504febdee89eda5a0,
    0x3f77ce18d7152c6f33895f77de1960d9ef6df1736b44b4f41f5a67488dc280d6359e91fcf9320b8b35a8e4bc658e204b6a0934218e55dcece3023851d82b0e907e79ffe21b56b94a3ba17f5e980c5d325196c85aa8e7715bcba48b124c233f52d4ef679c485a51fe98c74e8e0082cdde6bc92eb35f621944bf3ce0507192e4d92189487e2dbeff9dc217b0a7e29,
    0xd70c2f3791606d6129edbda39e108d959b6accbd8378ba629b6b76fbf94147ef0f8a12a54d680b5bfa7908d5b39d0d5057db0beddadcc7282cee] (by decide +kernel),
   curved gateData158.1 gateData158.2 [0x20b90ac60b6bd27640d3437d3658e935f5b91bd28f7237fffad642fc8afe8d62d7e0fdedcdadfafda93b877d661085f27a5ac380d0a44fb2c61ce2ea1e4949a5f322d091c22c40d7537a3cd53d1390cf5e522258d17d5abfaa05c40b79d7dbaef9353b91180b4020239a9b04c73b73e1a1aa1b2222577633d8af2078642e1870d3862baca621d5183d7a2ff1ff8c2bd05350e81bec7cfe65715925a136d93b95e19daece79c7bc10417443a53611bc40cc8243867beae076cbd6d32d45aaae748741a62,
    0x16be5f1b70d38f33102c0c34f9552254b9aaaf8faa38ca5c90c7b943f0e68fd45075e3407f3c62764232f365852a977a581089a0ef5755533bd85a0405f7a626fa78b3e0d7c73e9439c051994f2cc888fd980d94526226670c0945bba737d76ca530a8407a1b2b0f6f10c568eb87711aa33bc5a0157e9477a9cfef57e5098577f3b548e9c06bd00921976a765ab6c4b734b4eb602b9446beb7c870c489e32833130f7eb30a625613d9b232a4bbe139144a9e1b2aed799333f72ee31bc8f308,
    0x174488c7e750e6dcec5b7c4e0080cf71eac300650db5b6a945cdb2da5679639287667af3667a3711dfef7a6678fabeedfb4ddfee411bdaccd11b5596a6008e67ca1c0cdba7c51b83389b673a552ef857cc57f872a584be700c248528f49f14bc9762ebd401dcc95b58bda7ddffd00eebc7a573923c6a552938253cfb96799721c315526db8cc9593b70fe8cb2718fe7d35bba9dc6493b1e89958bc506187aafd0e3f7052fcc102129500ee8373da250d85cdd6f69b8180ff0e05b46b18d718,
    0xb5866fba4772d1c26e558a82b5f6bdb12f6fe22b601f782c2cdf457eedadc02ba76cfb905f4642ada51e809fc3a0210be56fd7d21e7e16a743463df8bc5f9081e8179cab7a493173cdd3e8858cb8787a76a62d6ee40268bd231b7d30325d14113f2d63776819b87bd6590da6c71fb481307c5a2f5902f11f4b6f2655d2f568308102d8a0158da657d962c4f192e58e978a5200d95f293769060a3439d74c2fc5e763fb92b5d88c05df6299297cddd7fa04757a837ec,
    0x3d89829312e14d6904c0b97c68c53c36d560153fd96687c64f91334e0407603fdcdeefc64bef73309d658e23dfdfa94066a8b8d438a68144d19820f3bfed096203c5c5e5d93da2fabfc5373b7522d68a7bcab0f8e27b3680b2b3379c5113e8833aeec5f31b6f834c0b6a16afd4b79b42e6218c2e1122a499c32291fdb9e4e255ee381a00e954c25511f0d8c77d86a4a712a10be8bd5d962bbf90f59420e52beb0d122e223f96fc52,
    0x236e5db01abec568498f5a90e869ba8dabdbc30d1f6f6045fc2398c5790314b19023d9b0004885b10cd6ccb89e74c1692073cad39d27a8d0037078f963794941cb601caf4f48773176e51df38ae50f23339b0d33f5271715df2d983d19b7463e4471645609a6e965406f7b57db1ab5cc3d1f95903af81c426c5b2534c295036b683a77fa10f7d4f3098c6bc865d012d0dfe3053289979,
    0x6f4978d255b7120db3055f4b58e41ef4a84793e176d783281be122c7b751621a6e0a0331c2663e8554f327c8facaee743481a99802427f56bef80b6526c000416c3b0963a1a94b3b275ae15fa82359662b657fa62ba8420908b490a31eb62] (by decide +kernel),
   curved gateData157.1 gateData157.2 [0x3df2221f2c043a67dcb975a36c8c5116103d8aba40b0e8e50120733f9af2a8d5b14fe8627b42c5cfde9decce55876a00d3d14a6b7a3303012ebad0741e7a8658ee94d5fb871ab94126ea238658a3b2531906c263aeae8514a35dbb28e57e49c6ba032b06d21226fa3bb5a21a5927a4aec0c8ab6f9c24eb5783d046c37fdf65ff6acc8f2367039b6d97dacd346b0532d110b6f059545a4d3dbaad308362726b59fd326791e6e9cfd69da8e14762e9d1552cb02f47a25c6b7035793fb85a1cc36013940e5f433434d060e79cc3e,
    0x3ea3159c77e7056bb3c41f5550c13b152b61ebb4bc4911143755acca66588a851f005a9e3af9765517f0376f2b42001eee1e1de6d9a3d711525a5f88dd398e159de4e8e1a85b330e217da7807895ef8916e50964d1715afbb5c6c02703d6ba5a4afd4eaa993c95510616583483f99899ba2ac4170afb902bc364b7f59f0c45f7f9c66dcaefd3d5d0e9667b0bdfbaa61f5d551a05b75a2b1752d068be7b16d588bba60851f81a3dc9f03fb331520d883e6f3045f8aedcb87100d1309e8fde0c1535630a5d226847fb8e6030f8c,
    0x2b8674662051fe9beeff8931a2ab3d6a3a2fba1a88b623032b5ca29a89c1acaf496c0d974f3feee415efafc3f3e3028fc877858d09a225a026b6c45ad45825e779304cead33da6f0fe75892d196a3e81a039760e7732517ae3992601d6171e8f17b2cf766505489d2b58aeee30a22f928b4ec6a8e7d408af0793085abbaff61bfcd25b38e726b7a1ec06162787ccf3ba3565f39b627a29ad5dd8d9dac25562cbf273da956d3baa925f863b43bf4e5d01d4fecb2ddad50ae162797de497adac4bab30894bb48b5012,
    0x2c81e65d8805d3c28550cf76cdb4527eacc5c2048c213ea5a5839976288e47351fa5e8353673838999bd1caa14dd3c55544652f71dd17278041501c78c9d1725ebc4db0184c39c7cc5c1cc759513541586b9a34e253dc47a0f04c2f11d77a9c5f3d5b8e39db40fd4e729beee00c1e9bd0e783f76ffa7d60f9acc033264b4502d7c3b6abc73d1d88f2bdecea0581c4e7dd6cbe464b0f21b2470053d4f4539f317f479a831c463bcd3b938ddcea801fd4884a66727f8df91ae1eb067844c67e65cfeb9f86c24fd89e2,
    0xeec5b07e9fe8e4ebbfdcf073ae521048669e04bb8b0c331ce43e9d8239b5858f829842e27b5aace7c00bbd776ef53f078c74fb602169848341883b297682e5c56cbd9d0b1ccbcf8e4874c4d4e643ef257f4163d5be260e80b8eae01f628f92bb6bc0daa4fc4bd7c5c990258e73763648ffb15f2ff479ed8a23d9968aac06118dec47488423eb622d6beccfbe2a1f7ee9a6338ecf3caad317672a3411076301f22df8b4285377c3cfa425a36bd845c9089e0a82f170a6b74d3fe4,
    0x50cdadc91e2913be0f0f9f34ce64eb92c45bee3e6d6e120ba13da650c161b8b6e3ed04ee5b43c1275dd8465dfa293683ab965395561f1ef672965ac584b3c0388bb8ed80524533a2e6ef484102b256df0cb594a2f8e03f33176931922308fb7739cced6c830178caa84f1425000ab0f463aa0cd70960ef978e50669781820827100c659c95fd62e4ec8b7a2284c417c788cb991681d15a88887c546c6b7b81a55aca6088bc7fb58db0b11e216,
    0x28af6ffd3f63c623197b5914d80c29019f7a77aef5d8c01bf96bd8672adccde4befc1a31a1fb222674a8d5e8dca0b39414abc31298f8de650fbb3867c0959853fb73d45585d35faf2cecfe6cd9db7bd947aff1741113dfe92f28ec7d5ca5f1d0b04eec1c6db3ecee99f18e5b47f0ac8f55fa588fec36c2f1cd41778765546bc08e80bc2d9307bc53aad4a0ce67e37abe41ef071de9a9d7377b8632dafb2da7d65beaf38,
    0x14f8babf207a93c7203965c08aba15122e6d7b946a5bfb138e0dbfd316fefc8052d1d95afb3cb3d3e6de40e015731ea78ebb6e18f6ccbc7279480fd7e2f463db84d66f16598908a00a1a4b4787f3df4c93558f2eafc859db4c9ba6074f93103a0afd3254d081da0aabbc92d4552584ba1309cd863a8e6ffdd408d4a0b166058d3e585203aaa7e63dab2113847c7c94bcb74b,
    0xac3f0ce0a2a6ca1f1ba8976ef746a35f305f7ba8eef331024a9718e4fe9cc1129b810746c9d983f3c62bd56dbd7aaccdb4d47c91635fe2c22923cf3089da978533b05e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch147:TileBundle
    (Certified 69 77 (cell 500025610241536))
    (Certified 69 77 (cell 680040010241024))
    (Certified 69 77 (cell 680025620482048))
    (Certified 69 77 (cell 980054405120000)) :=
  ⟨curved gateData157.1 gateData157.2 [0xa7d6aa3d8a604e0fd30b30eb71a9c9647a8dfb771095259fc12dd85c65247415e6c5adb7aa288a1c9918c7a371f31a30d42ed46e76d4e127759046c109924e6b632b036fb0801b5b1e3d30c7d475226f1d4ff669a24d1b80e96769bbc0add4212f4e57d6adbbace08032571a751a47b716c870e468a749c963ff551102313a2b8452973301281e386c95ac91942008bb0121f8c5c54,
    0x7ace7c8b70f6c89bdfb059fb3039904c5cd398c4563761fd8b9c7b6bfaf02941f468c61f68229eb624e4189530e00ed0ffa7bfb8d128292e928751545cc46020ca5b4af7e605a1ac2431989813770969767b95e6221f918da55b00a19cd3a221e1d788413f95c712203eaf33ddd624a3d4c952e2166f68ea2d172e720c83cf56fe8dad9f2c299eeecb1eb19160530d5f50,
    0x2df33c4740d06c97a43987267df46f63b5b1b8a7ca890d567a105a849a84b1947912249c18aa55deb39f945106db3c5da838d38ad28e7187d1459b0108f7bd126c68da0b262041f3500add0a12c776a0ba04de5c85924436da2e019c1b5aa6b3890c4c6e0a4304732f8ac9992799d042d82de8bf1ff9b080556c6ef63aa732cdc8c5596,
    0x44a38337d99c8eda1708a3abc81f7e0d488ee7e1dcc0a4c526249b4f68f32217f07d15fcde800c831f9c642a94a972024157ead9516579110312] (by decide +kernel),
   curved gateData158.1 gateData158.2 [0x1e95d4069d645761735a24b7c0aa9273cdab00bf38ebb81e0d9f1902a978b80056ed850c75686b219b09a07a3a80da64577723d11e76ecb77625a7f85c55ec00b58e0495a456212b45477fad83f454729780974ec430f2d806f8a4b5dcda732eabc550f230b0b6647188fb0df513e57bc49305c0564804f31c373bfdbcf01c405371d71c817b8256c2431bffcc6e2bdd385e291964d7c7d148475398cb935ec1f345b24c2f5c1b56a4183eb6f77ec49d09344ccb4575fba6a058d3076d29274c656befa,
    0x1eedf9fbc1e6e87afe9a6fe58591c1cb0eae7e367993f5008043819a23bba5d239d1a8ccf4e5d51ef0d2c8251e352ff9aabfdb60b10e33d22c283956421aa50da6190ffea52d21fca37028f5dbf588d694a75efde0d3a0982e859de0c15e2acee55f67f89a32e8e0a9adf7beb86ff83d8f2c13ad888d1d86d3d8410eec56aaab10178a596ca46c6c9922ec7e29757093800969b02be97841ac00a70d6591c49282636a4c2ca4566d53599f1cd6d2030e38001357e906fd674624557926ccc4bcec0db4c,
    0x1f4751eae363f4c0503c32d7cf804b754a52848b3a3473bc120a72979466eb4f0a8b26080ba8b90413bb6dce14c6975ac04c4b689394aec8576ab3783987fed738ff67c9d0b3624472842733b18f7becb847c6f894902aa4e1d5f4f9bf343b2d82534d47073e357c6ced25965450d474b2d6c953a179ee9e607f230d177827a6a569c1b4361e6a687fb16f8910c891148550916919b229c1c7afd76edcdec710d7c855e778dbb2a65025e91e86282e3cf768f269abf17c861b4b9e0f42a91807f4d424a,
    0x43a09512c04c1499b87aee9ebb0d6b720e9ff7a2e1f5cf7e30c4de4cf7a5de04b4d59cb526635cec4fd97a8c9662e11a5b6f9bc4e5042d14b923d8b77bfddc6e4d9c17fc6520bfcd9258977e119ba134d695f35648ed634d5d77022232cc2bcd117cb3f393d530aa12b3d854e89085735753939b1bec9262b481eb9b4fd2dcb691cd1020428bd9d5d87a2ae0e2dc7990cdc690051a66fb419227775978f51fd164adafbea365d1753de724e1cae025aba57ec7b51c665f3f67b658e6fb9e1c939da0bd22f09243a6280b6fe96,
    0x38a140da8568f242a5ca42324391b0e6092391d81e63a0b10a785afbc653f5e1ea852aec09d3db1f78dbd7efb4a57c86d904246d4a6db3851734dea1e735ccc0fff4d3b98bdc720569950dcbc13877950eb4e0e50bca92983815c8b4b458a59ba72d8e1b5416af7d8b072311f5c151a4896c1c74847576a1cda0b590542be233c8daeb166efdfdaf3a47e9f12cc03383662bf35ee132ace7041a19ac23009c5145167e22285173a2,
    0xe2e1dc7f4d11784f88855470ab1bb00faf10665960c378bd59ebeb5deee90f60fe1ba43285b544a254007171b858d64272a943bba30ca36ab46b9888e85045fac355b14f72ac089240c25a2014625e82379c4f9e7cbb7aef342688c0093acad6242d675ec1809e436b39b3e9a204a4cc78a71361036969cfa0c1749cf53c1f2065cbaccbd259b3d2652c83d0e54b810e3ff72fe6264,
    0xa87a1a706601702c072cf6a95174ec8e69afa80bd09912fecdbf717c5e9348db92e38236cda6ad135fa48b6036858f27aeea5cf09f658cad80097ec3daf7edd4aff32e] (by decide +kernel),
   curved gateData158.1 gateData158.2 [0x9f26da774a5062aced9892b3850c8df41897f4b75940a5699f58bdb08169cfd194b1d48692562ce15b0a3a4c1cb132e3761cdb98c519cc30e6b87c72bc015474140a199609c9aa24009a9ecf5ab288d8760c02d58a9a1d84a065c38beefaa3ed02e518083540db1679e54729a24f770fbf9213b10c446993581ee40d06d327fd457159e362d3ed821cb8df6ca59e4114d402587f6a8,
    0x24d18b9398c9f3cda609ed306d5211bd8b3c098ae30046dc13b6bd2dc4a3ba9aaa03362e510a16e703cdcf094811f7f3de08383c6c895909ced6f0e0752e53e9308630d5b614ed7e1edde90de7b1535052bd2492e5cbee97dd2c15cf6f01512c40212f3d778a875101ac85870b74fb8d60908f608ae34fe3f952e18d7851f2dea4df532,
    0x446b350c4d7e7d8b00861490bae083fd6422573765913daaaf161d71bd9c5b9ccf615f9bf045f30e301c6d12f01217f4302676a2ca93647bfb6a3ca2a23eed0e2718952] (by decide +kernel),
   curved gateData159.1 gateData159.2 [0x19cad9f578e1e2c0118ffb8e7a16b70d39235b9248b8cdf8ab1bf62522b052859d0816f403fbe2275c8c431ecfc67849770edcee4ac9787f01a68afe5fc8c8a574c93cdb82815889016ef40124464f820cbbea36d4d7e077bc7035fe8b7faff6552d643659895479afc1d7eb39b41ee3758179cfcda8e994448e70745f646130e6613fe7881086562a0705d187a74b07bd67776a85ea1e6f4ade0658778c6c,
    0x120cf959c6aaf1ff8bc6e5cacb249a337e87a2d2816780e72db325fd38212f26fcef6bd8827d5e8d3b9ad1f926ff51ceb6ff9536790039bfc51288655d6edfc41322bafe039b08aa0fba963f6961f6a5bc0f8fc3346d85d5f3f8efdba29669f0d6f6be11fa1bc26d9e49ee3803cb7bdeba9e13b5eadbce4f4d6bb1de4d7e7850fe8e8e90bb40ea1f2642b959b17bcb42f8bc02183d90c954fdc4e,
    0x946ef6bcd61f37adf53d5d2ce5f778c35aaac6f9d64ac1382e9376199ad2ad74c35b9e43fdc928b9f034a2ddb90c20230c9364d74eb5b3a7de5abba054e33df7aeb181e868dcd952ebb4aa979e9e1eab99c72512cb18811d31e7dfd223866e05b8fc1d6a62ade53bf77c682cafd447644c6106dadfccbb656dfa99c5a82e3017d42ece5cc95f73813085c989902cdd94aa,
    0x5d909a0e0964faaa83e07811a8368818931bbe716a97959706025723c9d9233f0b527f65ed232d2faacdcb9392b7b9fb5594e8d427355fc48ab8708f76ff4dc521f3275626f9af0443d32fcec337703e80dd0c0abfe9de9e5c496e3b634cd4499ec82f6b2350c2a93eaebffe428265839d6b] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch148:TileBundle
    (Certified 69 77 (cell 980054410241024))
    (Certified 69 77 (cell 1280078410240000))
    (Certified 69 77 (cell 1280054420482048))
    (Certified 69 77 (cell 1640102410240000)) :=
  ⟨curved gateData159.1 gateData159.2 [0x330553b74aaf69e72fb6c7c4b4384f14cf78e12850dd4e0f5658606f383d5a500b35b50d7892c59b9683ed9bbb58b1c3326e5c1aefaab8c1c28383fb6212e67932c5b3766a780fb759bfda7cc8f3f365132e406263bcafad6f0a69309bc3a47b983ef67ce45389e76aeb9a0f7aca7da95ff847de1a1cd5bdca4f1cdf61b84f3cf1f4604fec47f98d95deca7d2fa6359c79d32ffd9decf2ac9054fbdb48f5844abb5a2a392c146224,
    0x188f0384dc35275b2fdc700d85577cecda06e50008cf9e8e27f3e00ba5edb16ad32ecd27567b54fc642450cce37903cf925ed65b4dda3e7bf25dd92fc661dbc319b6b50813bfc41fa06bb171aba20de64672db79997134f73641964b7c8aa69cb04b2aa222e9af7901c6521a366515d02465c646875daeb945187b9f5b6d56882caa5abe8695f3ac6dc7501c4963028f05f6ef0c66a625a23777251cf6d4b8,
    0x893a457a776ff70cec02308c12eab3c9b1fdbb53b6ec09c0d37509ef44b49622d5a1008cf02aa58b3d617ceeff9353e7a6311b5b23b4fe92846ca9734f94c0a3d31289b9010420ddf70fbb63edd29bf76e2f66386c3ca56182ef15defa7c496063b870f45ada81c660f7a13ac2baef2fa229d8fbf3e9d0dd280ac2c12c9c5abace74047294da75be25e4289f2575e2db12,
    0x251a259a198062f2964b4d9b853d13a7915cc912cd3c0b0df777cd14c497d87a2063e303e78e48827c411926b7df1dacb8a0cd29bb06780b1f00e49051c0d0a717ddd5267d84245cef4f767946821947a8564ec8d073ab65c3cc6b432ed5026ac3803dd828bf35d6dd126844cec200b7a009] (by decide +kernel),
   curved gateData160.1 gateData160.2 [0x19bc666e3596fcc8d6a2ba04a7ec3dd704dab0972cd4862862754f5eace465202402f7f090880aff7795cbe868c03ac85059a6f91afee68c134f99d22e7373544abb62b98074342100fd578e7b00a521efe76e3afb0c3f358b24423f515f11e3e31d9d07261ebc737a10ecbdc0292d0158066b8507a3eddc4c50e1baa137dc95e3a066119c3e364128a99f6bdda99c16c51973cf5a871ad614680d4105e108,
    0x8c64c2951838097ee2428a8b3c8ece3c4fd3a3450065a5c4cc149b1178ff6e96b9fb75574ae04240e338f17f1f3f7fe34b2d07f930371a3bf3c7472b89215d7033bf521f4e4e6b27eeb6df3231df62929fc55de59612923fa4fc306cf080f36a41895dcfa1c87ac7a997d55e179585364f711c93638b5807af5d77263e361930b21e52320b4cdade437778c68db3568702,
    0x25278611e21cf635e87232ed472df698bf9f65fe2356cfca10f2caa4e448d2a20b9a84fde1ab381d7fc55f19eddcd011ec1d884a22a3105384cd4fdf73d8726fc29f2f4e66dcb3ebbdaccf5cee5d12da98a1093bd7c2d6ba400978c93a85a7041515e8919f2636ad035b0241c13bb8744e] (by decide +kernel),
   curved gateData160.1 gateData160.2 [0x6f5c9561d6b0581ef3e92477ce6f3df63155d77a7f42ee3a3cd866a679fd3af98ee84ab22b9c32c3e6bae51d1506bb2b62999219671d079df9df3cf7308d5aacafc04733fe34898d1c04fe74eb51eddf4ea342c0c280111796311711d97e2c91b3eb16acd4a6a0e7d27cf37544f9c867f2257b57a987b94431d85dbd9a1becbc3e0ea5bdb82a7f8638e637c230a7423736,
    0x1b6a82caa750beb4e3200e9761a72ad61a9b160821f75bc1cbbf46c9d7bfb139e42a8f2d24e02a40843aaa6090b9b3b51b9fdc9f87e20b540bf91a0e3defc6817c32ccb221274ba095d6cb88032eba5547f4f0af743846df20fadf49970cf910f8bf28ba499d6081b63c71618a4f7699425eb261527ff8c59888414031f1a0] (by decide +kernel),
   curved 0x9c3b853733f67cd2b361654a3f59a1d86a3a8eb8b33bf6a2ef7f1a01d3ca7faabdac974a6372e51c05fcc152ce2cb9b5e12087171146851a 0xfbad623280473ee1b6c484d26 [0xb760bde490665c36a05ff650e7eaf53a082b775ebe2b122570aad226156cc8119b4a0c2d0fb8060d48ce06911159fd9337dd4f0afb1dd969d98657f599d68e9a471f120190cd775f0dda067643b90ee2f261417b3393e82e204202ea2e8c1ed931d12b11f947e87632942b109b6aa6e516bf7f461d709e69862e5197f60cf1fe78e5ec599,
    0x3992311e246ec959a250144fd8388d822dbc8c2eb602613e53aa1c7075b86f56115ace3cac173281255bd876b6eec4f9819df0e971742a1c566a2e0160894438132a255b2830b85f1b] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch149:TileBundle
    (Certified 69 77 (cell 2000131210240000))
    (Certified 69 77 (cell 2000102420482048))
    (Certified 69 77 (cell 2500160020480000))
    (Certified 69 77 (cell 3000200020480000)) :=
  ⟨curved gateData161.1 gateData161.2 [0x4688073aa7737b48c3aa1b0f902d527794d77c4f9241b2f57cb42916c55cdeed29c01b99388bc77273748f01eaa941dae675edfecf6196c787a7166229421f28695b8e8610e8a70043479b98c430bb2478ce8c3700060e9833b0e3136bf4247d8454c891] (by decide +kernel),
   curved gateData161.1 gateData161.2 [0x3680e81ea11bd0811acc2287d73d16dd81cbbdb86933667829e502f296f086dd596316fa3fdd62085454b242f80a740691571eced1e873e041e17f80353751412155b3aa338e397ce1c2069bd11f471624d87521ce3916a9726404235479b92eb58ca99680b9e0005324e478a614a9df459085ab5cc047] (by decide +kernel),
   curved 0xaa4c256391ef3ff77fbcf06a8335eb3dd2808a1f44c67c8b1085d53b1d6637c609cd253838cfce11a759702220243c4811367ea3634c9cac 0x10d49ae0d202f082395c78ecb4 [0x2352015f72dacda2adbf63f5bbfd94c1fd308c1d9cd21b7648b60fa724f617471feeb5af9c88ef237e93bdc705e22386be0e520d8644390aa9fab48987f721369e6ee97d32f230d0219d93c27129cc985a346771ddfa24c6f1dab18a2b1bacabfc1c727aa4ada29d243143c79497c59631db5] (by decide +kernel),
   curved 0xb14fadcc1321aeb311cff5161ab35e2049e69c7a40c00d352e34c9246503be21ae3ae8d231b9e742e0f0e9b4f0c03ed2e80d408334c9cfeb 0x1191f498536999bb3492b013ed [0x1051814a9b4dd8be760b4e59066ac90f3a288fc53d4fbb90f83d7375fb80549c15000b2c5aa9e08904ea9636d32b840acddcf4a65731790c9fac414783ae1725] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch150:TileBundle
    (Certified 69 77 (cell 3840240020480000))
    (Certified 78 85 (cell 6250000080000))
    (Certified 78 85 (cell 6250000160016))
    (Certified 78 85 (cell 12500500160000)) :=
  ⟨curved 0xc2ecd40a9fdd7e7da00fc25f09cb365fdfcca725a28651bb092536da0ada82e8b18d5ce62e0059c0dec766a144ca16bd87690456f35cebc3 0x13022ef5ed6f664ab07175a00c [0x15ca449b395649006a8d1e5a466c2b2ffa7893f20d6d2102e3a434eb9d0ccf168eba154e2489fe50941f548a66a24991aa8f1b1657595f62e8e48495d266b5f9edd4d95bff9caa6b9c5] (by decide +kernel),
   curved gateData162.1 gateData162.2 [0x5f9d3ce659b702303cc81c94cf76d3c7fb491d0e18498acc4f1085b3d58ffadd6fea2572134597e08189d1542226b6f56c4761e286ba0e45f25c0412fdb100f801b4da024dfc69ba] (by decide +kernel),
   curved gateData162.1 gateData162.2 [0xe28e336e5a375c647b7e1d7695ca73ba751f32c6bb9c62621fd90dd052ef8219e0b6884d1013696d01381fabc218778589079c6f72f5a6d0b4e71c72f49ba] (by decide +kernel),
   curved gateData163.1 gateData163.2 [0xe3a71ed1d34374b5e3cfb050cb28e8e7368b8744492493a6dac7b0834d1e94e2139ddec5ff150fad65032f7ad3e06ff51ee41bcbda43031078009214e63ba] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch151:TileBundle
    (Certified 78 85 (cell 12500000320032))
    (Certified 78 85 (cell 25001000320000))
    (Certified 78 85 (cell 25000000640064))
    (Certified 78 85 (cell 50002000640000)) :=
  ⟨curved gateData163.1 gateData163.2 [0x8a9af83a5b7c54d1e9fe89e10f76c4ae97e6523760d222ec2dde87b80be15f2675bf27250f95479efaf319e2aa3ebc618552d82cb691a29066c1acaef2d2affc701f915eb843696100f67ffe2] (by decide +kernel),
   curved gateData164.1 gateData164.2 [0x8b329cc8806c44d3fd8574981733de334d790b78307d56d9692dceb0f69fdcce59b4ebcb35bb7391e0d4fca52ef7404854b7ee699c1d939d95656c6b005f5ae0f6a1185ab222c32a913969496] (by decide +kernel),
   curved gateData164.1 gateData164.2 [0x2d45395f6494d0556429f2817f66658115d1479f53e78fee3aa624cc0c149f30b03a27baf51fdbfd3b1c082732e572a10033bcd20cbe5db7907f74a2687bd07225f874faa806c67d04bd1a2e410ef880b91803f66529c23e5e6d87650923669b7960f4b8fe2b29c2] (by decide +kernel),
   curved gateData165.1 gateData165.2 [0x11e2960da063817b280594243838a72cdee8d7c4c7f2baa5335b4b32367bfbdefd79e9ed43fab1165e11bc9c08661e7664673067cb1efcfd69c8c3f8e18dae4e967de843e7fb608641b2d5853a27,
    0xb5ec17de63ee4a0ba05a3f1143802f51c89e6541df1f24256760ceb6b20a84eda39b831ffdedb983b03d407804c5dad65b5f43015d25e2190b8b317d5a32c3d7ebb2745fb15eee208c37050a4d6de7b2b76895703aa] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch152:TileBundle
    (Certified 78 85 (cell 50000001280128))
    (Certified 78 85 (cell 100004000640000))
    (Certified 78 85 (cell 100004001280128))
    (Certified 78 85 (cell 25000001920256)) :=
  ⟨curved gateData165.1 gateData165.2 [0x3347b01a1e96730d577cd4a166206f8c627b7d948e38dc07d2e390ac7ace1620b6df98124fe89a5a1493e258c51a20260eacafacc83e81e1d565af35e1fb5f017be7366ee3478bb7c49138f5cf78da3a0a3b1a80d47f48f8e8d810107ac58be9de506aa8dacd3edd7e8a72b9c9bac882f9741b0fcb0,
    0xadd1beef8d2902bc6e6d36df37cc17808bd50b444adbae0cc2ec72f6c5d642a580ea4b5996f50991874119e230617e07ac233f686948d5cd9abf72c33e3aaf2d59a392a1922dfb0b3eb28eb5b9f3480a9a144416846986b311d942a9472fd61f92d24ccc53fbd84e2f93497bac8532d7f964087c591db6a1b0c5cc99da2120d12f6d0d4630281326826341352e15a508a0ca4ae204bd73c83619606c1fd6f3b8bc0766,
    0x26b2901e806c7de46d5fde4d54040c7ec355b52e8f6a9c39cc5d2bc91b46825c3ffb3ab474fef11002406bb2aa829eb32c84962b166db434aa4588423c037f6bf4d83e5f6004fafa183b56515ed9beaeb47a13c33a374ceab281029f1bd955865b364a85833c519ab457ede101e003cb43739c8980f48dac1b2e942871b2bdca933c14a90d853ceeef8dd737fb91160c2e685955c3294c45e8e82f022f93991e2d33d64efeafb72780ae729b8124a96a58,
    0x445d4eedc1028c5468ede1c4a28150eb4ca0f5dd74151fbb7bec3ee35fe0733e5f0132739275ec8ad390d82e388aac28a5544d647d7fba2fd1f8bc0f334c714595dde3c5af521fb5d6a0892fbdda47fb91c7d086683099514e3ce64fbfd5afff630e52c836de9bc799ff4cdfeb9595b5065ea60965f6e48d077e7bc11cb849c8aab318c39e1e678e5125d002160db1a8120a6b941d2] (by decide +kernel),
   curved gateData166.1 gateData166.2 [0x152a2cd033f92d3cd088fbe34da13ebc1726b3ec92201ae1602cd10e45efec45b146c611a619649452d978d6c5086c2198df9d5f880ba7ad99ed969795c0dececc74af7411feeccabe61f8e57d3419e416da32305791011d71aeb65fa8791e] (by decide +kernel),
   curved gateData166.1 gateData166.2 [0x197d73257e5a2cf74b7fe87fbe04221bb35d6982780e41df41569bf6136fdc9d2a3f9c0ce27c8b41712764354c7503d057ee1022d3875cab8acd682b7600c4419b2f0786e062d31189d59859967101580c2bbaade63679047edf8c14f4750c02678a65a06ad7ce240080d6c38,
    0x1868ef640bba738c0950f2b6ffb7718802288cc1888b536c353864bb373a14d679f4adec79122bbb17691e8fefeeea03204bdd6a18712f7dbf3649b40809da3400d2babc57c2becb6b437215f3041726003ca183eeaaa5926bf91d1ae874aa5a5c76a80790d19812] (by decide +kernel),
   curved gateData164.1 gateData164.2 [0x378e267957d267fb0e1d4f02ed32010c20dffb96189330a27b9495f8fb4712743f665d60790dc4df583fbf36461f8367524be6ccb55a2d45dc663b459e1fdb20b4921277465a3388c623998999d8f8ab7a48ea62c64073d41245dbd85b6ae01da4bac20d38062815cd052bc8f49d336bcd68ea4454bdaf3680871d033983ce8f6938ee,
    0x6d4fc70ef72d1dd48aa90c493ea3f9cb6ce9601644d4b531195a12880dab353608a85595e53fc876d0983715e15a9c1efa8bf8290926c0f6d6a576c9cd7ade87b069f88bca328e4ec1e87f50590cb136bc7050a2e0cf25089e67b5f4e3bc8dac537752dd92fb658217d07c6430598fc9bafd7fbf44e1f90ee56767071a90017c65fade02cbf834fc3cadff1682abbe403633989e9e6a6c7ea51888023e874bc9e4ad18f7b7c2874,
    0x139c307c0adc22d63070eea6e3d1e0c96d8e45f749f109f435b8bca1c902dbdc28cb96397de589128603d39fcc5e14e167fa45d5b03da362ac3041ee49557fa410a7afebd9a5f9774048ca8434e07b7bf8098a6ff67025140898e1924a601a4ba929c1b5a3093e8b45cbc4c47a267a07fb29e33818aec9f1b1f0e8297817b80facb176e8c1d18f2aa9415cb8a1358f46c615509ecdb2a9ff841ce169cf682f812161e14c82d60665f0a8e7bea2785d6ea4,
    0xad579065b91611d0486eee72f87cc82acd78a33a3e9ef6fc2ba2e48c0303ba278977ae2e9403462f5864d64bd99382e1bd131a7fa46aa55bd99be1354bd6c5f4e8009afcbcfd93a2e5d5a64d000f7af921619bc962578640cc5c89b844d65f55945f4e14dd5518eae7a1adb47fe17cd626c6a8a7b0dd77ba6e494732f5e01cc25b7bedfe825de31e0b51f174ea3da253778ddcf30582d6ecb636b180c8aebb96099edcd0c98ab76] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch153:TileBundle
    (Certified 78 85 (cell 50002001920256))
    (Certified 78 85 (cell 25000002240384))
    (Certified 78 85 (cell 25000002560448))
    (Certified 78 85 (cell 50002002560384)) :=
  ⟨curved gateData165.1 gateData165.2 [0x1de05ff80de2054ddece712a16b1eeec4dca2e1d36998cde5dee5a5afa6a20305d430c0aa5a724119978fc9f21262c1349a9b10b93191f000bac2d551375fb2fbe026ee3751a525b5714476ff6bc3b8e4c9492061818bfee5aeb20cbde42b3ed0e8ff5223f484469343bb14e59107e07edfd38de5853d7ddc402,
    0x3df1bbe606cfff45e08247bedaf6dd7b4d1af0c0d27a2e4f884f3e4f2dcabc6904674cc7d911bf49572e796a07a371c7d096d8e3efeeb888290df9dcfc9f986af91d742f43096067b07bf35ab588d0122a5a3868a6af7d698577b4226eea91bb862f40e5ddef4ecd8701937515451d220207b4238737579ec58c2051e51f66068e7597165ca75c8b75fdd232030035fa9e1705924d08c1e02750c115d1d7e,
    0x129a53c6a2b7c9bd41aaba0537a6fa28823234afcc51a9b9ecefc05d56316984461e9161d58338c02f5f58c2576262e18cf2da10a2de9d7cca0b43523f74acdcc08e52971f77a8232eb099639b1a621e190c9f1e64f0d21583ace607b1a683bd5a2dacb65f38890924559241c8aa77ac39cdf8770cb7ec71fde02ec4062598ea55f6859f738b3caeaf8a3068a] (by decide +kernel),
   curved gateData164.1 gateData164.2 [0x12da18ff98142ac43914a5bd764eca04a1f8059e408ea7943e6b74daeb80476a6848d08615ae56b4314c3f65c2dde88e522fda4539cd168b2fbcbc499f9194ab548af782e68c9a9de70931cd07ebb56e5e78c6c5cdf799455c6d1a8739076edd0a40f25889e427912be9a9b391cc8e5c790d1a9e1f09b91d6dfa1fdf0c994,
    0x30f851d0fd9a92af3be42a54ba03eaed85333940d44a925b984b466fab58bfbcb70e9eb36be054df8189180dfa9172fa2b8d1b2b739dcb2806cc94e6112be32f94ec571f3e2e81c66a084a0bb4a0e3f0f6ed5a97d554d156a84da6e4d73f17bac48ed885f8ce77c1f131fc9584907acf4ae5413b8feb886c89afbd25ea3e7805c52c0777bec822efd90d3b1ea09910d7ec28c38f7acc872991e23edcea5c3acc54007c,
    0x9cfb4160891ae7102cd7145359c86b8a7cc2a25289cf71e309b32a8964457de34dc37a79d588703b19812babb5a4cd6d3b504446c6ad574f19f92ead6585fb5c94a13afa82efeceb97c19a3d661bcfdd1e343e989cd39d7dd0b1aa9202e363225a18b4eef3ce437a55895fac66ca7365615555bda6ebf0374378e9e06535fe7a3cff7b54054152033e6218cc25914a70682e8e436aa7bf85b0581c5111994f425380b26d0e5a73757079b988,
    0x2dba50770c7b99fbfa44d4db414a58a8b60e271db91470111b89c7e62650463a31d8d10ed8b250c4d1d9417a03eb8ec52f02ad1c5c0c8d5a77eec67280ecc4e2e021f7e024791051655611353d52cadf944314dbe5313d85c584b71f76eece0f7ed73efd0d916b98ec3eab61c57b77f9457578604f6952d62262] (by decide +kernel),
   curved gateData164.1 gateData164.2 [0x332a47d59c7b03342ad5ac2e728f062bd2852b3d5064f823dd5efdd8b336fb096b7b96c3327e5aad4d6bee93f795ea3f018366fed9e8fe256f73ce76b7d67ad986b781919337841999f90a25fe692122193807a44b2636bd8aec472b048bd7011c00a5d256194cd62ca20eca5f7ad3b6c2eb75bab0569d34fb91942039a4161a22efa88,
    0x17282590cb7807033f97547adfddad9495089eb7a679cc50ce60f5dcd66517b8a82675e1202d4e24192b3d5fce63f751cfbed35188ec763baf08d3f482abf8a275333923b7f7b8e261fa3529a7aaf16e91908307d0f2036b2b174e81fb37ddb2a0ec72ada8eaf64cfea01226dd16c7efc2868bc488206d7de3fa15c12377234bb9e1b216583806f454b06e19f19acf2bdb392a33a8d61fed43c0888cfd58b62ffa0a5c,
    0x5e68d9eed75c2ecc5eed8136fe586ae72c9be88b0cc49d627f2f9c84683f70c93266512db72e76c1a8250ffa2a48ef38ea4ab0b182abb51876aa4627e4ca452613729f27c5326acdff00e51293fdd7fef606f6e009c3c4910bd8c056559902221d5472b526b4a6174a3bf9e8911af75d400a2aa2fa5e2bb201c48e8c03cf6a3eeff6d5fbebdce3c7f59bb4c98163c24fd1737f0a32a4d57269f866ec85111ced63ded78c2f1e1ce737ebdf94,
    0x13c0d95f5a78fab4296927af9a86015ede940cd7009387d5b1106cfb02e886d7c84206239954992134bf8e2a722e056388e6e9866b903bd16118fcc540675258c5e4f53124d0efba43a1f12aff94a7f5a1433ff3155722348a3834488c5138026187a8cf3604bb0266ee819c4cfa60bd80acdbf9c8fede0c0d9fec5ecbb7745a0a692df4219056b7e27f84447ed14b2a42ed2e22c82] (by decide +kernel),
   curved gateData165.1 gateData165.2 [0x3358e5ef8c186c51a4a04c351fcd985ce5bf0373549015ca8fd2a1b2f39456ca86b87c4d77b841faec8747af176b7c0ac7ae9801fe16d594aa22a4c57e2c2ad1e5a31fd4b7b21e65a01125b4338793412ac2777c163fe064d178dfd329047935c914d5aa0b853715610538552fc3f57f81857f2d2e75b84082cfacad1cd6fc00b932f90,
    0x12306846569a037dd7325b7606ee967f5e5553eca85e538f59be2cd8bec8165945a2e5118bd583a082a74ac4abb887f32b0ffaf56bb95a777c4688aa261c48b997c0b8535cc9f1c7e19fcc8c8a628271ed9a3b816c6266cf93a72a2dd1716cede3d67b374029d96313dd8b6422ed4abbd0c3b0d2a29009ee7d62ab42f0c5615b672d1dd6d6f83a0a26ba263e3739c366321da1565c45d83dd6a1e19b24cb2,
    0x4ec826109215556cb5a51e05450f89c824e84f0177fe2debc817c73d3b266cbe214d6ecd6a4bc13b314404149989c6e3bd2ac92558fadd233a8c096e1a4d6b7ccfd54acfde4af5958b051237ed800d08a31c1dac8bd34fcc141f05783e6928ec3c943704a0b30177dd4fb101eeb2a1b500e0c80a24cbcdf3279579237da38ec11fcbe7313402e45dc19df77e636ceb961cdf83000a9f428fb29dea94fe1bbdd30a60cd8d964cc18,
    0xb6622375e01ab4171320491c339d8cf0916e828a554c386f3d69eb6dd4d64351e0614910f3e8002744174166d3a3bad51531954f89fbf60c4804c5609fd69b6cf56e283a8ee88d2c72ff10988c69828e423c2973ff9e94e273ad8c19b41756d6a92b69da551546c05909835cc2596bce23eb293e187d08834fb0a62cbeaf3656eda266145f68212b8ecf03c6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch154:TileBundle
    (Certified 78 85 (cell 100004002560256))
    (Certified 78 85 (cell 50000003200512))
    (Certified 78 85 (cell 50000003840640))
    (Certified 78 85 (cell 100004003840512)) :=
  ⟨curved gateData166.1 gateData166.2 [0x3386d89ee5a2d5225ecea58da13a6ddb09af30a4c7e80d6a2b5493c3782b97596b3c8a4b817ec0fb0d9b8a0990cbcba7b0222aa882c1a4c1e6bd579d96f5ae377f994245d990309579d9e8fb34cc9d4294a24d64954a546c780e59b8df7042b56076d1c6989ed0c79303e0892f9b0266c71128b9cb924c69836b1517ee002c2740899d4,
    0x14a16b64f4cf3017b811dd3732e23cf3d407a31865da80b026abd6343bdc5cb0089416f9e8d4fb47ee138fb3a7176e67116eb2276ae2087dcd3339eb38062d880a117b49e1757ae88499b606473111eb2339fb6005f0c870ceb124048de178eff788098e3edd9524e03ac4bacc9cbee636957c3ef465aed60cb1d75f709b1ee57f084ffab890096d80034d7816dbd4295e98d16160d673e7b30a5fc342f98,
    0x57429dfd7a6d918a000b52bc5a56950c8ddcc212337547db28c279ed957fa40d128d9f6237fb03ef9013bdb23b1feaf433060a693c2f0731cb22cf75736a4ed49cec5713d2814711116d57b92228d6fa9d2e0be1f620fe57b64a838be9448deab02f491365653ef2c67178b55fb18b7dda25a411573f46a6f35b3fbe3d7d47bfab58034e528a6fe5485ff1a798092071226fbf080f965aed1b78e467e61c12456c3209c18791fee,
    0xb620077d3315a8706f91f24e09123fb55c65cea18f5cefced564dba5e65b1cae76ad9871912e44794c5b6db5797ea21b4712f5153a178e0a2b686c73b248ba772e92a8cb2295bf6665724e853bb1eabf89abfcd56f7d15a6796cc40485989272e9c996e84db92f801693c1c0fdca6aca49a21f26de770e0162d07d1f686726c6144675744b691b9cfce353af7ac670e88c189a81a1a4743f60d042741869e7119e257ec4b51b4461c781bd5e,
    0x74e689443be0b1e5436cdce0c1978d5fd036adfe8be48efed5e07b5313f25b8201fbc5f2683ace5883ac724f92b261830b153dde355088261ce02ca07d3e7b456ec244325640a360b0221752a7c690ea03008ac56717bdc5d1a1c8208205c2dfd15a8d8d38764e361e2e121689156aa9b5a925045f9130c115ed629f00eff4c46f0bf2] (by decide +kernel),
   curved gateData165.1 gateData165.2 [0x4309eccf68fea5743446785835686dcac0f6ac0c81fcc526b76bc1d840ebdea5341f8f6176816b3a7bdfc2df8b85965c03811b1e63a22375a4bb135edf925acbc0cbc25663ee4f92f2d0e28aab6a72ac756c046d5a8a58e2d699f18297f76ea372594269c2ff2c24785a3f9fb0a03c04995dba2474c2171440c580b4626d3025a1ccc6f7078c6b16,
    0x1d185441c338ebedc4cfe2926b0ca98a8dd9f9f0a234be7131db38251138d3c474655e1b282a5573abb90b9d0d8c8f5510a2b67f73558e394d9eab4d18b8638207747e2126b9f4d319e8a56d6e22e37c4bb58b39ce90b4f91fcb1ad85a6e20df9acc6f25c6d6a96a8befb08ec7a67053c6f76f3dbbe178ecefe1dab5e352cf97d572b91892e394174052599a9a9c4dda8be9c967887136b3f4d5386ad0f8b8,
    0x93b713bdfe6d4fce09c45ff5486ba3a6080fcac1ade6ff2a748ef83efdbe7cf5310ad5ddf8b894a0e12ada3ea03abe533e8db6bf070d0628c312132fcd7972fd026d954f6922e5c632eb78cb0dc018718c4b85a0be08426ee1200e4ae7659c9b6db6518254747a622d613fdaa4ab16f31209065f612b98edc31805173b224f9da66eb44e9ea85bbfe70bc9a2d1e08b00e0d75f00e1ff16063f9295d7d4b7a11f1aaec82b2ed75a,
    0x3b2bb06b3d862e493b24f7028c29e13e0e33ff51722fbef6d51b83cb5ed048ab46c95282333fbc162cb691287f8b442f2e081a21862da400b6593dab41f2df27682fc8000d256fa5683df86c0ea0bbc2850fa5cf1407249bec50d5512e91b034b377ed606965868e92ec0a3ff9fb1c537fc94abca6c0be7c158ce11540db89e43bcf18d4c5c50b994e3996302c09ae418644441d27a2ac68b1a4fd2eff2bbdafdc6c0ee2a1bac09bd26346861ad0b817a,
    0x90268718484ac9d37e9759441ceb4a5fc8826e4721a552f99809459c87f035b8f47d5b68f9b6d9c2ca5536ec532205b23378b3295dde49c5f591d5210db24d8bffd99b0e831e84d9d7e9730594d04332c597a670336e1cc72e283991073f47afded5a93e3ba65108ebcc808aa518f692d09010c1bfe6f3190c97ad9035780757e01a20638573fbbfd8970b48dca85666fad2ccad309013424d6a54fed196dc182a3d49ba342cf38e845a2ed8d0b644b3848452ca78,
    0x10ac81983d8ac1a5653b29b86af5025544b9e9f89b19c573432abbef14979bf87a65c6790509493a72b6a0ccffebdea86402e7a82e3f8bee25acf12570506af26a062e8572265f535a03e75021d0c4bf855ee96b9287166e9d0adb61b827db679cfbb67cbda005a04c5b201d1997626cae09ba1e9f38ab4bf91c27160b073a5bbfa9d5181ab757d0638caaaf8c4bc7ba760c3b0759d852892c14b1a14235299adc37b9526ab7623313b483e4d3a50aae01012149a70472021bd8,
    0x26a6d46c1d121cc35941d100d1aa1bbdb55347269b98bbb8639d4a645cd1d3cdd4a277bc3f5f48cdababd88c15f7b48ce6927998063c407baf5fed5dedf8a614a9d6da288242273257651a8dfa489fac6221d5e7b130c624e69634dcf32fe3a7ce9f27bd038704f75fb897fecdcda2af0b2091e59794d2720f9a80896ec8e1d298a48c37820bafb31774c2c94f8f2591cd69ef3bfc6818bcfb3c4c74b6bcc41a422858aa646722aa3f29e76a95c4adafe63e4a6811be0b5f957fbab055890578051960,
    0x14060c2cf69742c4c87c94df42f793496f4a760d5ac25cd1e1d480c70eb763fa6bbf2bd8b4dc73a416fc9613e027265a3ba242108471d17be8564d84a4b6ea372ba6c8343c824975ecaad9df2fd5c88805dc1e5f6736a224fedb90c3b3fbb83192bcfdfd06d4ea30aaa124c608d62fb42077c2f834f2d5227d2b4e84d348774391908abcdb3e96593a824708f855df0f88d26ca806e10101e4b4c55bbad9fefda7933300bda9902af3bfd5039c88c8000ce0600bedd9f4377f22] (by decide +kernel),
   curved gateData165.1 gateData165.2 [0x59adabef34aa42b0b44196b82f1a3b88fb02f2892f0e7eb92f859acb373290edba27052ff7408e5ee2e3327b73e13c3f1b6d199391b532ba62d00c208d1af244b59aab7708c95dca281bc6d566b439d7ab864fd02c17dcaee91f21d30fe1475eb0a437b726c4e8082cde9b233d00213ee98974479e9fd5381a248d046092e54e5036668b2fdcbcbbdaa8b150a,
    0x122e66fc32906e653c5524bfcaf6d4f42373c4428a3f4677717184ae79ec888dd96a83dbe01c88d0c6d625b5ce038024fb1277fcb5073e91a407b9e761830efae80b7fad4fff504e5d62e9077a12bbbd39952b750086b1c2b25d0967cdfbd1b2b0538d27f806065eef8e0b8bc512281539840bcef73ea6c5e2c616b437ee7eaa7eb251b7c4a82f8bc2be5f9cec1854b25ced809db8784c30c9bc4,
    0x28cbb792e7a5c01e531bdb283e577d4075c328565580509f0507562f389b1a5e3279e88659148102bdc8552aa2002dc0c425401f841c93beacaa4c8dd7840dc143400e394b15a6819b7b9c1d68240bf61715368783a8ce516314e3bc5dbf9be9116c016f9969b586064da0741e755e2aa5a4f1fcd34754279c13158f6e81101da0da6a1a717c00264c3cc11468e31bf924f541d16c3f02c582bba1f22cb2b9435840e66,
    0x5cc9d95ccaedcf7a507a33228cd84530c9d5fc16964f0169688489ca768e1075ee94d66c559cb9c5b72051bcf70005fe5a407bb073a9ea390f40507603ffeda9aba9f208cf25b446f39c59477aa0adc85ce61872f7f2f8a998baf318ef7aa544913db2df6070d1f981176f6c24f6da3c377c764a9748bfa4ab440a2dc1adafa4f847cde62559974061822d8f0de0e33d6e0f45a2d8e0ac990b6dc1a2c411b64cb54d8b35bdadc773dbe9b48e2,
    0x149bb20c56b7a8c458c9d7b314ce7d1c5f59a8993a9b49d4b203208e859f03f07fd834ac4aaf8f8cc29f645d361e6f02650608d4f1f7f93494ee464ea0249509b39ec6580f89701d80c7a10d474829f4b3106dc9d0774b6c994028f7232831adea322a14c824559b83f23892b9779e84ead9d0bb7ad342b1cf262a231ec2f80e8445e122d03096892c40caf66ae81d4221fed37fdc4abce5668d306cbf21c33b10b12f55de8a26461fd92a21b7eff303a,
    0x48b2ac3d5f6565b18693335f98e3890da1358147dd58855f2400eb26ef0c743d1bada8db9b5c4be17e6459082d9216837b5709d5398c946609d50a91ae6b0befb0d0695d43cc65579fde878877736f2457ef27955f179912f89d45b87d1281b17d3ad6040fa83d0a717b4d44f9ff9a3a68b68055fd286dcc9c5fd5db90aed0a43c8df6674e5a57b108f3fcd3a2b09484c2e7c93d7919c56437e4d3ac3361c904d7a28dcd2fb1e6a4fc0769c08978990660aa3bf880,
    0x172ced13bf5465420eeda258f00d0079401f680b3d7325178c22e298039f50d4fc75a599359717750c13a41f308d234ae31584a636e1a9eca1d7f444f5b909cbe04a353be6d80540fe07b7d89e104c5942b353c3c363e73693c245475b77bfac6261a3f2bf76fc2602340d7e9138f8fc88117f24c4d0f6a75c76af85162c776c0ae0d6] (by decide +kernel),
   curved gateData166.1 gateData166.2 [0x83500d6d259e81cae8e7746fab7bb5d29e53b2394f01e4880485c65d503597d997ab5173dbbc2bd26c70413d9d06f8fb72677eb3df63c5d4e4ab081966290f1393020b02f0973833108a565c115b9d629acc537e758063f7b85a0254a73631bf69d57cb24bdf47f4da01aa27ab1996718a7c0c763c42ab42ef4e7499f472eadabebb7bdf806c869c24ab86a7b0d29e7e02,
    0x1ac2befcb3b52d9d959d9580f1aa216201e16a9ea6424ccbdc2144231e92852a8bc56969822b0903e6d7d46de17c85c27aecee227fd75b7dd86bab860f9c62c4dd96f1f5db50be4156083c555b1ea8fd346569db9c91c13145a772271bcbfadd3e70df57fef23065952be7791614229d36e51099f2b8dbe1a221f9f3ae7bc473c153078bf0917dc8bd0e075148ef778cecc063f398cc6582a4b9ab3d2d25ba,
    0x29aa3c16e09681c38e4eaab7b187f0cadc8474f412b7a865aae8bf3f057b1e3c012c24b4af7e4adc1807dadb88b7c0315b1be5ace82a3327b8f39d150b1adfdae713e0cf2cfa4685f0f4e8aa54093a776c964c102b138eb1624848766af21b76750386b42444ff75916e83dd3114ea87ffe80b51338495e10dd9804addbe65b44b067b51e950bc09915d3814c851bbd33fa87fde1da46fde2c994e6f3b1b4be6acef5b0,
    0x5571b8da62d8230f8846f99c9e996e4acc97cb7e7eb4f8adb41c72dad97ab3659052d576d867f3cdcf6033014c37a68d9a257f2bb0fc85eb0e7b7e2da499ccc14109c7c1e877605854ae1b7ab5974d18eed5cf04acdb8172fb39b7685802908ebfaabba88ed3af5b86e3b38ce1bf9bc21b1fdc874ab5d63fe22538794fdbca66d2db78e47e9adea39a8c9e43ef062c4f5f35e098261d1f70723c9977323b63a30372ed6e1ed354,
    0x31db7001370e1cae8005c65a812c99facbac99006b3537c98c428ac92d6878883066a323f3336c34990a57af443bd98e1b6d227bec9b6d90bbac1ecfac85aaa1959a46e0d0d1aeb388094dc4b2c5b58917efa89655ce22dd3ded9ce5e27039f384a0492771c1f8d19fff288cee6808ecc465902e28c4538de8150494d5dcbd86067e46551b1b61e138f9b550d76563f6b0597e3cd417b681e915dffc11bcebf781e9cdeec3894df77d29eee8,
    0x159c86e11fe050caa8da62007ac344582db2091c28211861df4c0521547f4f1b3296cdecfe4bdca45016087c5bf02147de506b693c965437951ae340597aae7bc1687a43f014e27553022192f8eede195e74ef8aef3a5cacf523cb678b3be74794f6138baaf8470998db6adfb872ae5b371cfb88bbcbca64bfb2] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch155:TileBundle
    (Certified 78 85 (cell 100000005120768))
    (Certified 78 85 (cell 100000010241024))
    (Certified 78 85 (cell 100000020482048))
    (Certified 78 85 (cell 155008001280000)) :=
  ⟨curved gateData166.1 gateData166.2 [0x7128a78cd48d3d523e47036d16c9716398288dd96b98c15b9a24a77079f6d2b751d9f32d09905d5baf891af98cff912113fbdd152b47787753d9593468e4da8976f669d07b17fbd6f80b33e717b5e0b744e888d8c69153b352f915026906525ea28fb8512d2220a48cca43e4734d2f6811c6b23befb9f2face5a274fa7fa02674babc2e940f6ad4c9f629b99b5aa849c12,
    0xfdb4a04e129d7d474578cd9f4585c0a6bf6958d758c7ed433b23eff40a85820043a912bfb50ffe5c2cc0e89c8512bec9f59566a05d399b8813cd3fcbe0369701bde3296ca7e264d0cc00816d8a0c8a64379ea2ebb69ec9194b62108b04ab72bbf294c21b6123d7c1c5791adef89c94e6db6479eaa452c2a04bfac7c2c738e94b593d226cf7f64514bc0737d1b8e82c48510863b44d376c12a31a,
    0x18ab1eb3bbd6de996d543ee2f3a81418f2935d1e62b7ff132ce6f75301849b6d0959d6948596b2550c2a134c51ef597e3938ad4b8aac48c6f65674d6fae84dff1c99d6d68ae061dbe810b03d42d0fb4edb7b0c223ee12c52914352bc157319768a3f181b032b7ae51c6719a020231ef8981f3aa67515c5bfe30fc6c1360dc6bfd8b6baa1f7b6df9e254ebf20cb17aeedcda25ac9b385afa02c41685281fe20,
    0x262413905cfe981c5cd77e83bd36a6bf33e82755ada8ad739b8eb388253b810a079dc32152c2e7030ab5c9a6c41f6b89066687531975c967ad831ae7f1648b7ed4ac3a0819c916f9bc6cacfb381568228aa11730c16700150fc03ef48421147bac0150b7c7a44dfa504e2bd69c3bf9bc812c8c6d0da0537485e971e6581286fab03efe9691eb14c489c302377ea1f94c7961a6ef09f9aee24c8a39235676e2981fa65a0,
    0x3b910e04340b2a79633958fe71d8454a6200888b6d9cde69bd23fa5d93eb813e1f8ec44f6b8de62ebd16818893d1f46c793aa189bde8756c041d6283b8aad76bea1029aa8127a10a567b423a5f7c0cdbc073ae71224bc332336032500789bfe39875009096a2ab48ba6f3164134ad160db0e859a93f348ae555b7f11c23a0e9dd058e551aaa720a868315bdcac3174b3be6d0433fa04cf75fdebdcb57566c81a956e3af9f7d37c7a,
    0x5b7caf208bf7b35bb93230796df5d7f6775ed8f003b88fba6193676c83fe33b268e3f05785abb214bcd8d63c082809244822bea46a7257058e676617e8e27ba3874fd6e7f0bf08eff8ad1a32b86a3c579562fb131bd1b3d4d04fce6e9bbbb2b84398df300c90bdc81eceb747fda5f8da2d5ccdd352beed73a589ee907de1d6a4e4e056f685394be49da06a41b88ec6ceb1d744c0d47629f8f2b59fab989fd593503ab612353e6ce9523df32d2,
    0x5f466f38cc45bb6d7039e1ae8c3d630603ba6331b70ea35dda0df4c3bf781f20191775bdae2632611be40cf95ed40bf44cbb8111f00ccf960b127dfcbce5aafda8e5aee8b051e5bb262ae4d1ea39f33a3d3242a56663e3736d159168109b453f2f58650e9f07ddafd39ec34e5651f7831cf126a6cb1c19b0c34cb338d9e0a77f3ef3f0e019d47781d711b2cddbaf6d3943c438169ca5ed6e4c6061a185f385ef52702dfe705101e23ef394cc22165cec,
    0x1c2c84f6e132e13a48011589612e8c7a43b36235a8750009e688d876092f964159e195c0c41c033affaaf4333cf5d9141e0fc02d589429a183b49f522055a0feb445da983f92f58c6b69839d3ba49e0ab5aa4fdb08a71a03f6e6fbf8243d7bfd4ee06a9bbd8680c4de00e39236471a3ff97149c07dfd70f2b74de5cd56b1cd442ce9978a0383c7c39bd6e2ea] (by decide +kernel),
   curved gateData166.1 gateData166.2 [0x914f8875d2049df6db20caea2b456334b8b3abec8e2824bb9a25a939ec8673a9aa516b399c7c4bc6fc940a215a17c6636d6087282cfa862c47cd06aabd2711428be4306449c3a12b757b5ca7ad2b1a51365371d1b63a177b46a2ce977f7edb92b3781de15ce890a8b6ffacad2997b9d1f39574ce9315d8c5a6151c6ed410d7f1d308b478ddb07955f3789971c5a5422a4af4520df30,
    0xe391d8063c48b55b2957050ffa59e45d40155be853b17165bf6abef68023894945f65af50de7a22291707011776b1932b3c12a08cd8069fbe855eb3fa5a43b89fd734c728dfa72fc0b37f6dc7f32a02a66db8824f5b8966a48803fcf97226464719cab4d6e2f1568e5f757a36ba1800d5ac27c8934af2c100b78d61d75c1281c7a710fa1603cde688c854ee562278955ac5de609c38679f68c40,
    0xf558441de859d8c004cdddaf4402e22687c6b4c202abc7f8acbd1842482090361119aff6c9038e14bb98966b56a3f5aa6657108169cbee3cc7051d2c1b76d7058fc1371e79ea939e43e93feb1cfb0980c651c55673986267cb01419cbd66575e534a0255695c9d6096572c840aada3d8d70854535f8ea095cb1d5bc3eb6020519b3f8200bb76e657be8ad8570257a28c6262c40fd741aa0137de,
    0x108388fa8ba859cd0212ece516f97d7090c188b0326c94767f5c87925cf6ddfb3246b1f198e1b2d7da4426272fdc4315db1ded278e7441be4754c307cdcb1e109856851c596876f8264f7f1e45d26b7bee223d24d309386d054f54d88153f13de823c20711bef403ab0e4f646016211a8694fb7399cc2956c31242386c38d652a3b06daa76fdb2cd7b7bbea337357c3cee60ea37a46957da0ff12,
    0x1a7d3100c5f32a7c0d7e05563f24e12ef89595844eb0d267de2669b41a6cb51405948fac577a46fc5ae253eb9d61e9387156711b3a5123fb52d13394a9d7d8ed3801cb6bbec818adadacbcead5b6a089aa7ccf95647aef18f4fedbe2760875dea1c6d3b08a99d5aae1c5cb5d7d270e56d81306598cf5cc59bda8186c5ad547bd830fd5968f18fdf9d900fbbc0d441bb192dfa60b68b2f508610f77283432ce,
    0x16b3c8f897d25f91eaccabff5c8ad5a765f2e3350f242c83d9ff2e86d584f2dbb54331689c7df8a409fdb608cda847e5d25090801c45b4e207c28b06dfa06f60c70cfbd32ea0c23247ea8e26c525e705a5c23810ad42f7bcf1dc4f064cf51f5d36f2f8fc247c83fa18ced0c33d1a148380a397cbb2074051cf8ae] (by decide +kernel),
   curved gateData166.1 gateData166.2 [0x1fc64fce4279ccb8df0cf9077e7a76bce31e689ef050eefdabdaf9f6f45888a349445cc6a17eecb15d35b40bcf08034533e5630df325d22e1fa06e0a77f84534d01f2f7b18e8364521d8a5f64c2ad1a2102ba710b09602ad3daead9b09ab996db3742a9914db28fc000c64c67407ef4ac14a9bc720be39fd9e5c003dc2adec77b10a2d4,
    0x503e5dce903afcc79b0fa7a07c2237e2759eb1b581f386a2bd6da7f2456ff89a4b743176a7c0e815c0891e01977abcee33450cd6523f4c447b368a970ce9cf2f33bbbc1301efccd6] (by decide +kernel),
   curved gateData167.1 gateData167.2 [0x4c8213d53eca11227d3493ada4c135e262ef3c4161c7323ad46ea0335b259cccf2ad507bfc28814ddb6420f5466fd55c27255d1b7fed87420a1dfa1882dad6fab988b03bafa874e24d3e1e78e6f5a62fb0745370ec3c340d23ae49a71edd74d16705d05773a3183055,
    0x962926ae7521248d822bd0045c3d2c3158e7bba6f829f4007cbc92941ad8ad5d33b3a048f4372ca95842981804d5b3226aa017245a09444e04613817dae7230b779a9c8c89fc2e6e7a7859e1f35b3c9a43c5500a21b5ccd3cee2] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch156:TileBundle
    (Certified 78 85 (cell 155008002560256))
    (Certified 78 85 (cell 210012402560000))
    (Certified 78 85 (cell 210008005120512))
    (Certified 78 85 (cell 320016802560000)) :=
  ⟨curved gateData167.1 gateData167.2 [0x1f3a7bd807961231b2809ca9be962ee06669a1999e729808e0408b96cc2717dcd6bd416b4da045050c021e572abd1a1aed65dba72853577aaaf72c84e14e951cb8c96b71aa1f4c5932b0a94a7f4f7eb16b209f849e7444864905b251f0d3f881340398a54f765f532741f0b008c7d5dc7a8433abcb60d8ded03674ca1f266d2df467e0a10aea64bae385f15ff50432548,
    0x3ef73de8926d7e24d79494f7644b4f6f57e10e73dc40a2901298496dae5274d34c48021d5da18a8aa23f78e54d70ed2c33f55ba1586fe8957d97c10fbf5719823bf6b5a9c49eaa2bd6a5a60d52538d4e2b2a4e841674fb515a2e41399aeb86ce03ceb03b0c618066cd81d3ca2e7079ad91bd2880e2bc5a43c41a53d529e330337b887d0641e13af04cc661b0460f5ee1c7718f338af13faa096f698d4a474d4e81adf2b3bf427da,
    0xeede16d0e41196d6716351264fbc34c11fbfe1644fd8e1da65305d700104c5904fe0b04d8281123665dd88e159aa65a98a19d1be88080099305cafeda6fe3d21f704e61672eb9f00fe894ed028fc7af8218c6a44e5756a7bda91a055dae7b2327c1870b8794cd5cfea5800155bce6c7dbb05725f57a01d32548a78673febd7c020b7ec6d4456dda6634d012ac05d2b05468f7cc7e3865f025f65d98e74dbe51,
    0x4b1a6c89849e6fa515c68c365972ce859ae574e824418ce414212a38c520c94d6abca420b48936526774fb78abc7c13aed94cc6e82ecbbab0a0f19d3a3d9531c77207187818502d580fb685fde51f1bd0d95014eca212997a8fa] (by decide +kernel),
   curved gateData168.1 gateData168.2 [0xd7c2d189ab872404e2df0609de6fb9ee4d97b2565992b139d4bb83d3247ec90f2a8521eeb824737257bd233d8787b86a6c127f5eda23ab3b520799887e44b90b2d9371577c4fa1925e19255c809bcf35f859f4d7d290c847a57f8cecc195c4a885f23f8d4d7ab8981199061aa046c5c628798d6bdb2c10fbfb82abfb747d83eea376bc4bd4d9b4,
    0x2042ee4d232a73332754c5047b805b71cb4c9e6db993e7f6fd1ffa1305a18eb5bd9716565cfb65381596bc5ea810c32d7423968ac597e2674d8918c50e225f352ce59d26df7ed779c61f16a36e98a4b22c112e4f5fa8bb052244a450e838286f4a5b113b48db212e4f4ab7a86c6c12d43c5c435ef139373729a3d36522e3bd2eed026050db167ccf28cb3e7c735,
    0x18b98f9e8007eccca92a9566040a7a61afcca902d3167ab4a1f238717ff2e855fdb15bff34405f9a5ffa64086faffc8325f08ba8e61dcc2b22fcb2a2f14fb279fb10b981529efef654eee2af03647bc84d8e41e3d4e86b57e6c4e339cd6e7d0623ef0f452ce2ab4e9a918347f75bb8c84773ddcda9b13d4e77b6eba586b498e7,
    0x3b9237f1a630ab0c0a06e0810b6dcb22da7c71631983fc5104079ad4bee95264a7e6acf4d90178bd7182d316f0401e0ae44e5ba76565a47bffc33f4299d4bffcba557245efe82dd755ad2b0e35bc99423a] (by decide +kernel),
   curved gateData168.1 gateData168.2 [0xa6cac8fc12f72a97514f4f41019324d4a793dc317d4763907ea2420368097ab3dbfc14e0fcf8d925f66038833c6e48384f69577786938b2b6acd81effee7a6533d08a4f670e4bc7669089db918460244efd68aae6ee7fcd0365918a9df59ae53b386a9f68ae269defd2cf81565b095c1280397ea4209c954fa823c93f0dc93ba2caa3e50b3e3dd1b9d04793811bd4471f6384b9f2ac,
    0x176c40a47c2ebbbacc9b2c6f820565e4f634b4486ea665b25387ce2222dcf3cc763e192260d3160c4561622f6b122d563c3e3f167549d7b68d22ec8fc8614183bf02d5346879b4da97255b06f0127707870e9913f24cd4cc9cfeb1e7fcf3ff3965293a33d9fc9656caf2987836638964d665def2f89483cb79bfb32eac8a36e009dd1dc479f079d9a862c6f28d6fc3a059fdbadd34ec9343719e72bcc3f8e4,
    0x19406d334f642b28c78043d96a7010d929375242c2c4d8ef0da2c8c6464b75bc3a1230d14fb9adfa65b46c372269751034d6bbad300042abdf6c2db9fcf34eb3c20a0edcb86a12d490b22a08a779b174f11be8ad23846180a8440a7f17cb8d45ed9c6d21ad6f4310fd91a6e329d3acee311f84757c28f15fa7c9a53a7c2624751061033f402caefc2389bb16104173922b55b2b233931fc228a41b6d03070c,
    0x27b2335fae0e14365fcf6f6b7a4e25c9369f9acb4741ebe048c2c69deb57b44751532eaf91ff50391595b17395c9cc9f7b64015648052b6b14ba168335c35a62ebe59b7e8257967e0a045d8b23b6343944c89cdfa20bba58109b26f645ba9466fa6cb5a8dec74a6aa627ab9752db2b21003481b5f7e0f10e7bb1db476c42fe4b28c8e9a4f4cd73dff592e5ad19c4fbe47362f89fae35bd6efa5cfb7c2dfcfe962132abc,
    0x2c2bf064b8f54bdd93a080b52049db42ba71ffb658bfad2fe29258d29ea306b61164da6de76a55f8f1fcf523395ed0041127acfd11ce0da02de778f003def14b297673172674361817a5e60ed053fa8474628cc62b43e13386361c876409df1160ed280bd99ebf3d3d9b2018157605fecd862192922be605530903648706314b2ef4c115c46dfb1bc6c0015ef1e0a657b20f4dd227299aac751b4defe0f51622c2390e8,
    0x2987719a92cc611fcf132296f3a64c8f4c6ed64ed05d526f3165fab2900731ab53f0ea244b63a349f3b734acffe9c5f274d7a4f5cc9f2a2d0e1af50a231d38869d71ae79a77124ce6e0482f91fae9f17d4cb53a43d17a2589decc85aa177385bff4a5018c5b845d1dac9419cb7fe31da664f9054ee4c165c8f9b091ee002e20f8e41b704ed7a8ad3de774ae4dfd41013263b3184af7db7a83986a2b5e55ca9b8fe09caf2666a342,
    0x6baac23be821e9e3a4253f99e77314fc36ebbcd24b5f3dec6c46dcf089a9f81c0942460598661203ba49e03bed0e9265edbfe53af37e76ce077e8121797aa6c7f1c2e0bde35be34fd04caeacc0a8b056e3126b096ba5b4a36010ae5c87c1a536a752e03805bd752] (by decide +kernel),
   curved gateData169.1 gateData169.2 [0x12ed113f8417c31cc04ee1d1e360d1a002124cb343988bcd6187041c2f02f5d4353007cbba910b66efafe3d1909ac26abd37c4853551e5a19efa951c58d19c4d801b8bd45f8a5cf573c01ed668a4a2a7c158b17ddda84fb8830e82113cf9e7edccb3028e73d75db15a95b7a29358afe776723432df0fc09cac44d61ad454b72ee22b108cdc0132c,
    0x4d137b595245a53c120c8d51362340315261e269016cb3f8e9bd8d9593cecee166d845017717d0c730f0fa13c3d56654e29dffe432a202d975cdd9193ecd966ce036420f0c34c9941bda0db51a77ca737615387359421d220904a575d4d8b797b8998763eee3eb7dc18a0a12db0a65af7bf2b5ec0901c2facfc79422b731f86489879cfac04b7beac5a20d0f6401d1a9a6cdce5c62ccb,
    0x36b9710118bc54e74d2c67ebe13b3d662f5e6ebece67c2ac3bc59d6bd0d007eabe23894341d6e46c958f93b8f0801801294bc60bd01490265c9da7d1d0565b65a3b4ce88114719d6ff6325be8d773e94c4931633f19bf1453021838841b67973289301eaef0cacdf1131902f46cdb9d4479448c5526b2118c8cfd58c09125a7746c31820b955feeddd,
    0x23ebe1f1838be713f56d2a2c7ca83be1d405bfb54764b92b1a60758c1511f23c1475f186e0e72da651efba60ac3ff52fa8e7f5aaa72f488a92684ecf9ea024b9a155fe55ceb34ae6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch157:TileBundle
    (Certified 78 85 (cell 320016805120512))
    (Certified 78 85 (cell 320008010241024))
    (Certified 78 85 (cell 320008020482048))
    (Certified 78 85 (cell 500025602560000)) :=
  ⟨curved gateData169.1 gateData169.2 [0xfa461e3eb9b5f8d207e98a07461463de42b8b1186891eaafc11be5bd91ae28d83a3ebd4c4b248ca7a0e7d967a9308decefc3a69bc25f05418f9a8474e13d1407086cc86afc06f2631628e2ea72b4f2f43e5843da7053634d3047f1abf237ad636a2e04a994aea03daddbb5f431d90baa56ff9fdb6bcad391ab3f645f96479651ff2bf3d7c5d3a4e3e468809f3982763a14141abe0b6a7099b3b0,
    0x23414a6bc9e8ff9a68555b46e3e362ef554925f0117f745f66a32f6c05448b3f0bab3af7e47a36c39a30b45b8cf6e7661a4ceabe0cb9572ab1dff9433a06df135b224c58cae754b6a3599e56af2388c10f71ba9f65b265cbf4fc4378d9cecb5016e692618dddc06019beee5f0b238efdaaec4d28ac5e1e066d9b12bd78a3672176383c72ae93b925f0510f8eec17d32ff8015df220c3b7a2da3bd306224ee524d6b99f6,
    0x25f2ae035d96a1f926a54fe011374020c0c945aaa30a55de6affa01447e53e32396df41a89d828cfc4d5cee0c30b8547cb592fa59426d9f85b8fd584f13c781fb3da567c8ed1a4c9647b712c9a97a3b8c22e2055522c6936d17e242be58a616daf635bcca12dd7846a464690d398ba46329eb32784bd1236901c81594bda9104ef5176c137d54248c76a87665d82cad5f4d450bb0a9621905563e6593171e8db4a03ca8,
    0x2a90e27fe7c3a72e5317f7b74d1d67a9b4389f9842217d7e957517dada91bd14c137969d3a2efebd370ca93ebc741bf1a9b78af6d6d3ae2ea4edf0897f3c32d7fe75f9de1f74c38536876cb7f3a9b3740160fe2c235e2383f260fe3b97a2ff5e9d5f3b3f802610cd86fe3333e71247f7adb6a58bfcdcb20212879874766aa288ea2e32855ff9b547a6591784bb02f3a7f4c5469bfc635ee0dbd1b987ce2727399eddf2c,
    0x428862a133bcefca3e190377416f78f5afa833d8794e27f50589367552f9fa46676bcddfe91210e9bd62a97923806ddc6e4b5e2805e8f3bd9b553c37faa91dfd53b1dc98984e04cf9fda2453b23e4a7f42187e3295edf027aae9b9e183350dc67acb791af032bc120da81ec2ffab80589d58a5b1e774d32b96922c91f837326b63a87b8913bdf7735d142f051148904a741a273fbdaae40714c925,
    0x28eb22f9f3f721545b0b9fb9df1165f8d262a85ae7f52ad5bae16bc1b0c3f0b7dbebab39fa6f0dd2b52d214a7437e7140b7aba0f97b9e7eaf96f75ad3984b596c7231d66726e8db2d5c560fc23f3af28725195c3e7a] (by decide +kernel),
   curved gateData169.1 gateData169.2 [0xbe70955deb66ce2c0dbcd24578bc148257dfac4831482a67f745e9fe36de6086f6d12934170ffb935a023f1f035df617c4d6a5dbed5c960b77412ecb935f7dbe8c3148be72702c1995faf1f3ad4563600fa75f353016aa73d9b397fc6c42f48c0482d469908889041effc146eb8b7f0f88950078847a397c6f5d59f71f792143aaea251c5fdf93ce42286eb290ce1a92411b91ec4f89b5d614e993f802fc3b3a47abadf00d34fd6bc8b5f35084e277a3955afaccdcb8f207c948,
    0xc8bcd35ccf5a8ab77f4643337f6bacf43d3e6834aa167bd6ae750aaf72708d11a93ebd93f82d101104e3717d4552011aba12dd76da357f5a1e27367fddf295e58fe7b1c0b077cc780f02e28c249b6d8861bac7e552c48b85e3d2d2e92a2104ebd0d711ac476324824f199fb97b4547fd92fe5c869fab2590ffb7cb91a43f17e1f777733045b67add738c711e35e7676ce3b711a53c76cacd90690e12bd70213c0b774313fbef25abc8f95ebf2dc851713a2a0098f28f9edc53f2,
    0xd06df313f8ff2771262f3e9c190a11f169738bb651efcee5ea320152fcf81308e85bfa491c88f65eca8e0526b6ab9de361c18d53841ef0554551de1c6cf6fcf043dedc0deb3a60771e393bc0f5900233c3d714a633f7d355c15a52f676970dd64199d8af90389c34087742910bb863b68c2e788e4847776c6042f33d3c14615bf67e529cebead86f0cf7e8223ebdcd9891a7a7d8c7e387e2eacf5cef83575554e2c34826958bd96b38d24132a22eebdaa08e7b6fd0cb93a09d94,
    0x96069b69edb99959166be9f486a5e917326736beb54efa6c07f92cb59645e02b1d5c100b11ccf8ccc5b1b5fcd109d98203971cc8885494737649cc84688f1a2110aec6fca8fbec95f6d2d6f809742fa0b8f4693acc22e9a3576aee34759fbf3624deca8685cf8ae0e93428010975c4834ab9b44f153929ef2c63673d13398214fef7194eeafadcd9b79185022fb6ae3f55319858cb37f47491e5c4b19fae3259b5159c950a5a73d746a7b4fd5613ad3dfefdb17d7c6,
    0x6d3158e3f7f0d74ae6fbde8595f460c33abc193a3ddf7b2719ce4bb1d45de4c5343b4719a7bbeb5bd0494b9add8075f02124d63dae6d53d26edcc187987fcb86c176f5402268cd8d2e3eee6512ef9650df3419effa793a53f56d8617ca82c3a1bb10e477796b1273f2d6fd749abbc0146440b2734112d73430b0e52e46d77b47e2c4967e503a2aab5296bb52b1ab124faeeeeabf2ef0f5a2367ccd7a4443400637164c1dbcb7a7a8d2f0701c0859045280,
    0x37ee32d6a9801c7cef068c7687f3a84f7cf6d6898ceaacb0c7e5b7250f338797c9aca0a174c8161a63457be39793dde4483768d3569b373918cad26109fb840c1dd5031f154a6fc664fe2daaea6432489e429525fbcf3241d1cdfb1b34459727c4b471877d5d660f2fe5f69666bafbf80d21d27559e7d22e1ccca49f111ca14c17b5efd325ebc31a1ea36ed92dc8d988c18492822ea3299a1e5679f4e5284d149338ae963db84e2e,
    0x3cf09246e6a677e728a3acfa81158e37dc0004ec1a47d396f06ad622feef7c89c5a579af6cb627a424f9fdb3bfd8e55a88d0e7c5efd465eb4b09dec21e214b58100691312969d815b36967543e39ad741c683db11dcd780385bcde70c8f77f01800a201677a8aa461a059b2c381e68235d08a5e637cfa10aa5aa4f0e8a9c17790b3236abcd89583dfcd8eaf20d610d3de8f52fba40143b99e745d307e5df25dd3ce160e75944645e,
    0x7b28deaa2b501f8e342a979d92eb1fe3b415dffbcf3b0ed832f153087d3e79a70621e85186624c7423724589b54523fd82209705971e5a91eac6ef7cf2adbda9f6672290271fb0d3957388005041de8a1abef8e6fa91f38caa5d6923d01d60354cb82709fc45358926f5ffdb74eb00b069879ea24dcefd39ece] (by decide +kernel),
   curved gateData169.1 gateData169.2 [0x64a6a52809a907408469e24e4288af2a78942858cc209706dc304477008a626c72ee253a1b1ce9b119afd52ec32ba4182f8c7ee429243c8d6bb383e7c0f7f568e82469e3c18815bb2e8f2a8403ff2849d075f66bf703e207217f563c4bcb6887e215c10b428cf83e773c0b17372f1a72cc09236d6a5944c1c0b584e07951e355d12c1478e3882ceaa41cb6661801c515cc,
    0xd466a664693b13adbda2649c90f33d90bd3dffb7a5a014d5ddce6ebf1aedf39b622b4e787f1831838479eeeb57846c9b4507e6c6aa0d05908127714e1599b4c680728c5f6e8d6e213c91668360daf5f584a49eeea7e3bd95cbe6ef8f39c480c4102d96a839289b7e386198988c82ad413655db30d2a] (by decide +kernel),
   curved gateData170.1 gateData170.2 [0xb0cb1d1ee4d1bd5181c93bad4d1edee8a57f0526ed71e223619d0151639d51da0f4d49201c86f58d1789cef240bb2c019190fb88283e75db3094a79ee89ee7db04519ace3f629db1def4c1427a6572055607f1e1424678da0a7c0c3670dbd7fa2990fe534a87f5c209951df4422ca6001540c836b7bf3bdffdbce7e6945753abd55aadbdfe700bec520e5c97710ec2151893f84ba5c687168a6,
    0x55c4dcd97b190d8ca7bdefbb0df08d47396be41b58f46f892fd2987a0597bac9b40ec13d5fbf0cdb4af8afcb8e5b9930d1d937768d066704959e0ef5d2c21ea96b0556f250d12a88bf33515a9f0732fd7e960bd093e88e25e20bdff2c94753336faadf6bcff8364545a9ae27139b9fadbd21b945b58a7b21eb5fafbce81af886833554b08d9e8c2fdcc6a302252e557c40882074284edfc043a8826d1ee87013bdb1d5810a17538,
    0x9ae55cd294f826b982346a164b4d4966b271cd8dde440090f34d827df5e46a8c9708be4923238de4101f605a0966783621a0ab92c02f9924efd56c241f01cf4f886b34673e839b577b56c95fb460835c6ba70f606f0532957b4511fd0f7c2] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch158:TileBundle
    (Certified 78 85 (cell 500025605120512))
    (Certified 78 85 (cell 680040002560000))
    (Certified 78 85 (cell 680040005120512))
    (Certified 78 85 (cell 410025607681024)) :=
  ⟨curved gateData170.1 gateData170.2 [0x1e2e256b99bd20d1f45cadbc8b0fdc3257df4d89157e3462f0985cb69de2d36e05171a8471365ec6d6a6e251c1b0b3182ec94b93955c3761117705bda3969b42b4104e4d06dec1fc6ddd6c231f3ea13d6c2a660254192a32e11922ca06e30d3d6cf8651f53b9af8a83e947338edf6463272b2b0f98fe9759ea3c63afd38db8e9c910bc7b6aba94b49a8ec58e737062791ad50253394d4236cf33fd549d185a102b914c42f9905807a0707be200e98821593950ee599afd6056a91d0406da90f40941d5a,
    0x40bb22b7d082450823fa4a44f0f7b3f65874e11be96985336f9d2898e5dadd63a2467c35c4fcabede8c6661131e7eac8d5ffa7b909c8d702bbe7695be0801c5542fd4f4bf37a78278698f21b2abbf76f606cafe60c75bf00081e1ed9c10a38614d50b34b754954b20c5c3e4dd75e34a5873eb49575858169949d6c7768b7efc887371a4ee6cccdb4e65e9fcea36c229f1636783cf90c58c4b263e61f2b945388779a009a3505a0ae4b80b830dacd4077d50d3764ee7532c4e42cac5a164887f20ab839286925894b24f0bd68a,
    0x2ced07fac1fc02119e4c638fbcb5e0c0a09597cc9d054d18ed61d4eb7dbe9135a3e088f4b0a96bf248c8bd4d8744c4ab2fef0ee9bc8cdb23dcfb0bb956d045d21a7bd6898118a72c7384c0f87c0d474bd9bb49a9b0b5e0cf764b1551aabccacaf5d563f7d36d28eae29f7c24e4fb4df6339461dd37c5f6f95c213cd61e4d281a40222e4aabb61cf37d59a7f50bbdf6e1136669b960b8fe97a312bd5404ec067d373e08a1ef62282284c3a970df2b8dfc8c56a83ada845fdb89a3a547d4c526582639d37a54d9160e,
    0x42f55b27545ec9de0482b781a39032ad4f6b34be43c1889853f92c84b4737aca0b7770f3adf15c2d56938b6d07927b43367f6d20f39707dd9a166f0739182cad729cd32b2121c9e68c743c12be298f8ec5f8406dc0b7345b3329320aa3bbed0ce7f8043581b4b81823c6e4e476b7c8d7c2f7d1a24721e7bf2c1209af4905d948398e190df20ff11dca3c6321b20456461afed64293f284da0242acbaf7f5ce5bb7bd0d6e9137e6e652caa84d9657e0b68c50867e2755ffb8bf78d92afd5252d0e46ced580687b5e626809f080,
    0x162355cefa74fd369a4d907f44be5c589717677052327bba81d26e76fae81c0673d65af88a7ce1402c6f1b791bbab0369a7c779d3abfc5990700e4bfd8ef4a23de8f3754846ee3c23e425b6a5b4fdb9880a13596e8a1d67f584b664aa2c7d8a33ac28346c6fca636e6236bf0274f1e9d5bbb45a9549d565359b783b2aa3c8f1e988b4d4fad0854b0e9711bc405d2a600045f6949938382a245e4fd45584d406111a9190412d42fca746db44a499b787e0dbcadc8c34b504b92c80075c24496,
    0xf8eedc47a6cc4668c9e7af693291954c8fb489f2a8e80dc5da80cf5127590b995f2e56da859b2f9bd67563c3c7e47f0f10fd9325f64b5327acff7c0ea20e000f5a4eae6fc2641e384258b2f71b1e396afadba26fdeea261fd688dd44eace4f62b6020397d013ba66bbf6262d93ca9aa68939f9d85ba892686ee50b29933ab515f1129ca0629006c303d9c3afa30ec51ceade73c9d5dd609597abe94f4b63d4d13cd114cbd3a6406139dde2c40ece6646989434a91c33665ed026,
    0xb305e5b0c07a3b54b89ebf83d69c45f53e30ce0800c117988a74ddd686703f5b8c6a3508cda4656bb8822d163db33927579aff76f7280e40dbeb0531326a1f3aff93340b4075bd240323618e1cbe4c24cb6b98b85506ed39a212207cbdbc6faa7a7eae1c08c3621c55d895c182c465367c6b888c6dbc9908aa223d332c89e3a16127396d1d56b334f9221b725d3243ea9ff9eaa8b8532c60dd1bf73e20b2eace9ab07ee5393b5a59aabbc8c0f103f31e51ee48ef546,
    0x5b79f8a1f8f1aab8393a04892cfddba1164061a7d45820e1365735f9774f27d9d89297654947624f8c85a32a76e1c62e3d1a22e4e102608dd344bc6fa9efb8d5693ba56f22dd96a96b66c250c64960783e487a87de91de676829c6656bf9c00bcac5db80be3910204219d1677a2612d1e19759c08953c79dd41a0595e0ff478766b26238d77e3ce0a818c0993516d688aaad9275f9206e12e5882372acbc8172aa0323e2a781dfea7e3abc0be,
    0x7adf7fd70a9bb3d965ce92ace68213e15d1c9bc41f13f3c3d63668edab5c9eb65ca521088d4fd8b00c182d7672f91e20a5c3ca3991e05ab688c790c2ae397c9cde8e5d0ba4f5a03fd5fa0034f2223746657cf72521d571e0c8930039e9eb93f60b43372a68f331a488743ffe66e5df0b78508d6b5d0d4c2bd94504001207a6a9fd4a6bb91f8e452d6560a37e19bf1029bf1395e24a0b0897561f42399e2348f,
    0x1c41cf61252652c60c6fb8564456b69603742f1ae9c7efe57c64376d8419d5c7f923b69560610396df3237257f45c9ab9fa589708c42be28a4d644f961c7e638114c7c0d1975c27f16e5b77c6] (by decide +kernel),
   curved gateData171.1 gateData171.2 [0x6d70a357911fcac9a5bcf7157f4b4b822b53f6fa8f2ef6cb9161a3fa467bed84ff9d2f9d5d1e8dd5fb5692a27c307e3d439d20ae807dfd77fcae101e6094b8077a06218012cb70bfb67c772f1dea7cf766fe554ace165531c552f41327b36c3a34b0081b299b2ba5a3c9eb688cd1f36c5f4020520f917454381a2add23779f8a91652a69434d0560fc26dad5a205cf89a,
    0xeaf44e7c1a742bdf4724f2032c4b4e03f01a7b375e1705471c43e1ed3e97c7db8f6c094219355188677400d8fe6b9295381a457df7a9e4116d09a208abb58ebfc275b352f6900485411561df2fe1c60af0b55d6ded925d1fece3d7a015384d850e90b0bf99d9dcd91977449f13e94b51e175150d8e7dc9a0d743f7] (by decide +kernel),
   curved gateData171.1 gateData171.2 [0x8c38d1e8139b73d5909e9ab9837a84a6454bc352004c4f4ec5441d5237a6a8c9ece19923559d583146b0d0c57ca066bf5fcb1bdafcece454de511d8196a7103d13901044e78126d6b8eabad2b5bc01ce6eab63a413a4eb0502e42564a20aee02a8c57863b15f979e298b1d0e91474704929dc43cc3beff1cce8b55eaf489a303764cfa890515cdd42194352d571af3943ac9d4a0b93b6ead416f46916ee4b9f53a006b1a86119561bf4ffdca3229869b021f94857eec44049a7959d00ae846e4ab068183b7ad200721f641fbb2e996a11190ce6ffea,
    0xce635f4442e2d6dfcb5e883fd7e90c30951dc02f9c01e9dda52dccb7ae22777888512d49b43aa9751bbcd05ca9544ea8de67d3332a3c9a51838ddbf834fa64278ca57e9e56dde19aafb8b7abf121005b407f1f360f1a52bde96a4731a4aa0740f78cc8c8929fd466cdbb1cd7c0286551384ed97978b7cd1750aa0c373dceb4d0c715affa0aacf3148038ced2cef3dcbb233869e317479449ad3f7683e9c4455f679f4db5cc02b9bd669c46bddb2858d8e634feac83a1e6355a0591035e6b97aa0c77bd93f0fd8dffcd2e8670aba5a2f2ec3927c12f9ea017b04e,
    0x43bf02408082a1133ba5287cdcf08bf79255da96610cec1bd924008211a2c017e3b39d17fa278b762a86a37aca39a1e5d287e73b9270f7c35d4430fc551e75fe7103f9664ec5fc2e4225a6b587dd3514979df8fed156341145539e16855aab8a5a560da749ad84966ef552ffbb0eac341e52fe55658f7a2d8a1bff2a7e6201c0324e06a4f0930621f2d0f57ea17a60059950c6ef7895b634eb02d1e3f3270181d9bf133dcc8fb7ae64dec339ba9175576a1a2af3dba703749fc4c690686bed6bdfe65b8a999817e47509c9d62,
    0x209411359e3563a7c56a42b3399df0d9edac6204afc6c19416a9f6292ff014c83a9a0dd5a46a0ad105d6d91d70f7ca10af0c37cfc1441b08f6011f70daab255541796155967b5a677cd6e1088ac58657eb3fd6cea0159e65716e61e742243f08ed701dad599ec108865b49e6d29d1528e5a56a282ff57c2a182963509a149f62f309b6dd28947e891c22e840f638af966472f623416804056819ae1f783b885ac6394a0a941bd20f0fec81c626b583ba7b710e0da2014acf92efb79d78f43ee3f53c390,
    0xaeb00f07b0f4b2a82312a44a1dc4ad91cdaea1277a26ddd727c6bedc31e55c0e9d39df3e7e8e3c719f0ae5a7f98fe61da837179569cdb18eb20af63240c6d818f000ad7b2ba9bbc9246f193e2ee6aa995b62f2dc1aedbd6668565a4fb3ac6e83c8bdd59cf58b646292e551d86f9386aa742b04940584d07bda6d50bdcc804b638af0c6527c32902767c892326647ce09b5144663f4df952eddf0df081d171c32b6461212fd49706662b758705e79237f7e64f6d393e,
    0x59957cf8f5803792c77ab957320421817c2da8d155f097796a0c51648b2a9f6127a107549f455ea8bac5d54b141123dc73cee364203d17fa7cc13adbecddb4ef4e8b388da85bc5c4e5b8c1591eeb93aefe0c4da2e12e509edd90d6095f970deaac0ecfa0eeaf9a20dbf533fcf55ed392247e3e621d4d1e99b6674e5c4ed6f07858e990559d7c26a5c1972bd3890850f369d6f0be1b8b928b2e056f34b10a54a92567ca74e7db4bf1f9f58fb2c,
    0x1641157db98ae1b54ad6ebfa81db5b498d445814c37021d933f0ac2dbb7db328c8938b2d186647cde328602158d4fe372cb8ec588f7d66f241e8f833d4eef84a5b53ed33c4c1a76c6c071870fbdc7b1c8f618c8af2cd6721960d524da10984d766b96a2ea0dc690db9b2891e83bb7994906d351f6161b28b5f8ebbed837403f90b7a9f625f45e1181a07e30e6c59b0c656dd849bb76] (by decide +kernel),
   curved 0x290897eed73bfb04cc1fa2099fe4e1eba3a598f94db523cb7c0111507135d79b3cde5cbdd28c21462dbf2f6887433532bd6c 0xe767b664bd36cce4cebf518cb [0x2e80e58541e6c9ab30b07c2ce69e4900798b5a041040e1bc723a09dbe278a7c5fed364609f85b55cd4769f8350348af0a5b8f2fbf67fb88d64d08d57dd6858a9e9f042d934ad9c35ed89017fc97a48ae9c56e863dc79c1d5fc354d27e340761313e008645304044b06ba9823777a2af4710bb74285bfe8ff5c94dab924903e6f9abfe346b5aa30409fe8470a2bebf4dcc5d9fac57f998539c74e446e148ba1d1f764292abc3dc410,
    0x309c16e2bed0dce2ab297be7e677119ac4f7e87f5165a5798ec36dedc7b20d46ebaf909ba9d18120f84015b8f9b0f635be7e7661ebe58bd0e371a4cbf69e4b247aaced6092131d2e1f23df3f472f1203c354afb5af6d168a517bc222162a3223988a9a4cf86548d402bed530ff6e51e4b6512dbb9c4805052367bfc2c65868c561a6acab86abb9c569fa87819212755afe27ede9893682620665a3786a31ec09e9315cf5b4e6ac46,
    0x2388fc2f96a8b33a5230f5c22ab8dcf1b44213ab569a8e3f95009d25515eadbf1cbfc52e5df6e28ddb5471cfa9604b13f958683a6637bf4585d926ec3496d8363a6daf310703481c04ca8b0e5d3668101121b3d40fbdc3dd2cfb358c1e3328e7b689de7ad21f1e232007f4ab6886b4916192a190b107fadddfd9e362f5e5b0c5d6c5c3c4758ae58f65e24eef25b4b1c5ee65aa1fb6bd1056c0a85a320b108c58027ab6c,
    0x12ac76f08820e2a0411277253ea5283a231c80b0ec995dd7947cadc85aed6a00331fb5f7c665a1f2aaddd6fb72e16daff87814cd361354c4c2e11a459b8a8dd6f287fbadc5c7117902038e173078d27ce9b6f4fb8dd0d0f4dd044f2ce4d0e69ed3065bb179e89a128bb8f4cf2f5b44963fd798fa88224b667e2e2bd770f92f62a543062964655f7fec3068b006989499e82c183cf2eae0e258060,
    0xfb543b446f4ac0620015fef4f44e2de36ebc2c37a38e4f7e8735662b44a5183261e56bad3f5366fbd4df2f0f3f85e12d88f51e31f6728aeda4e17bfda976eb7e95c6c39a2a523aacd0e5e72515d653eaabbbc3709ea7b57ec62] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch159:TileBundle
    (Certified 78 85 (cell 500032807681024))
    (Certified 78 85 (cell 500025610241536))
    (Certified 78 85 (cell 590040007681024))
    (Certified 78 85 (cell 680047207681024)) :=
  ⟨curved gateData170.1 gateData170.2 [0x45addd167eb4926f5391742fc1d8c2081df5d6e273bba1161263499ec8042bf5b196d32fd919b29d9fda37e4f9c287bb95daf1291a80811eb38c656a177b2d61000694bd1398f9480010c4821505b10b9e38b2b4047472fcbdeac6425d3d72fcda5c2f3805044bd3a4479a03065e36678c7ae0b188d8f0a1d92910210b8d9b4ed87d49aa70963f18dcae092cee4aa631b7527c678a99ee4908b916a8fa476f57a4696d74c5e6c3f49ecab7ff6,
    0x31a55e25f3e78777471e06ea9d2c50e0a584e8d3a195459cd850cf624cef17e63fbb6bac16210d3bcfea1f2eb623437f8df125c099ad4adad4e91113700576104c44af51f28971df18d7461dbc05c8ca2b648ef2d35ad366d62ee17e2bbc5ef26fefafca014d3f6ecceb7828658cc0d60d81446dae42e9d834ddd8ad0fa5b0e9c2d57e69ba8f5acc70303dd5af56f748bdf5f95a3c3108bd276e9f9969eb1d34b495165a7b7ee290,
    0x2468b6839f62d2fd3824007c80655a72f0c288c74f6029b4b63b6b38246d77b937d32065d9bea81e91f1608beb5505541130ec7250a853e9ac211446cce21c7919856073a96ec44df60bb13509020ee5ccf23cc85c6ddad8defc6b9afcbafb9c499bb8f575e2cb5990f0cd1033a03f928dce9f3ebd4fffb165ec4509786517fc6d27f2972d3a2a22e215a796312216a7eef678f30036cc6de5b0783a258b3778c861152,
    0x35811f40972d27b4a2b539847715464967eb28462ac464a8cad071d5b82cf6bc022aaa46a4f049b42b01539781574b13607050615cb3f610afe10044f70788a34478fbc470928eaa5a512f5f9387302f288114823a25d4d3e4bde09b9cf5bc387336e654cb6d60be70d56791746f08bc4a423e22ffcd648a113c2dc42b187c277434f92992da9af0341905fc70276678d42138cfc8f6f5,
    0xc575645ae9c8f0b299a49485d04f8b1163844a4976e0c6898c79fa6359cd3a08662939b4dc6ab0ecd3b74acc0af96b6b40e580bc292c9383ea9cbd074651b429e601b7ebac6b23d8f852d786] (by decide +kernel),
   curved gateData170.1 gateData170.2 [0x1e8951fad200fd479d52dbd7a1e023500a0ed9773e9576431c73697636f1231ed776580dcd04dab525c3738d0f35e9e8d0ee41162b94d012e9bcb73bf7e1e9bc333b89b99107163de055a6f013f31255a228671a93d4119a9d9da67fe57578cf106b77c30934e4e7dae60c5f86bebe2a0c6835827abe8052b17028e390955e6dfcb6a4ec838dac441d3121a25aecdc7c3e12cc344939b9ca80aa20e4dbc6cd099606a58,
    0x15d9f06da1ef655a73627b5ca3afeff03fc3effad65dc91523a5884efd51b76c1a502270372f478296a92596894d0e3788c43e3f45d95eef5466ee342afd60762fedf7457b4e32cacacd897cb2d2f8b510ce085a0876922d4f62d6c56f10df89670821dd8b977017c4ee63635dad326f7e35dd1dc7d3ba2a3bb264d01caf2905da03287f1c448547828b935b7d0699fbf77d8426b0e71c31a2402bbc510206,
    0xb39f64374c3fa0091796e1a6831ef787baa8f3732d0e3a3cac6498c85230455888e195b3803efbcbc45bfc51534bac22b5afbc5c272225bca19f957da0a8fb1adbc21bc3d685dc1f8b59da5e74de7577adceeb0f55879037b6306fbb1748150d2dbd64026785d7b86eba470e858c4cd51059a19938e65e513c2461d00372e67fb8f0c108615ca0349b2df6fe00463ad967d8d3498fe,
    0x11fd47eac8360169f83c90077ad57daaeab10bd2cf29ce7c7d0dcf79563acb840fe417ec483afe446db72427c57b59ab66f0479d20ef50264ad04c0d977937cd6c56b330c5c1f5bc4a3a6c39b67aaefb3649553d7cee] (by decide +kernel),
   curved 0x290656e8799f488017925971c2be41c97ff8f77de3cba965f780ded3219cd74342d62fcaeb51d3e844d7daa6a68dc49f69c3 0xea159a1b542c8f6236f65cc8c [0x48043efb6e1bce9f6e02726e32ada0a629cbdd40d53968498b184c5648f20af29fc1de23ca61422318961915f6eb2482cfac5b1b144c8cd69032f6a56630f95b1efc73294f897e12d4776fc4cb080de71167f5253dfbcfc71c0d2a9196b1c686efc14b7612576244fb656fe48bb858c21364b02c7fb35923c5f68a0d6390bdf2c7ec330990a9bcca1e1e88402bf24b201443b94d7b89159b7ce1bd3497b8c7ba99aabdbb09364f4883f7d67e6,
    0x23caca18d17426d53ea176af3cdd47934d9d603f35ff5d7513fd55012f207b798e1074196a5f5236d1eddca12a2977f3704153033afc9c7bf3135cac45ebb4d6c9c4241a6d841b217377de4a2f9dbd8ed8765a8ebc26051fc3d3d9a524bb935a76bb4ccf6dab9e2a5231f5da3f576c81612da520bb5e509f55223362dbd942b2c8b84707aeadefab408ead29906de0761906221b77a677a7ae0b4ea01761a35404dd0ce,
    0x238130d99d12c046bf51266ddaa1d4a63d4b021d2a4ddac04bcf7208e29f2c450625398c4bc8bb37460e07bc522a285bd308ce6df06e60da4eddf63df1bfbba6fea08154454f9984a3c36f7495476cf46601456c0443f4ccf7b0f99bb15dddfbd9d3ec21602ea2458fbe117b43e7670e2b42ee041228e3d3767a727b1a22b468b37c6b72bb4b863c7554074afd774c75d9259,
    0xd2a59b74b13648618f1930e8b4e5a9b29c937610c3490dce0e6336a26c5a2e61381f8478b99b31396786c0e7c005b870802ce97e1b5793ff8f86e5b6d2a8f93c50ca9637929820e404660abc5e819f0a2] (by decide +kernel),
   curved gateData171.1 gateData171.2 [0xa1c6912654003a7a7d798d5899facf80cb9eaef374b80361a4cfcf3d9f321d8ba674ee01c2e86ddd433d684c2a8fd384a6ec0804dc9759c2c899fafa3f161a30b10f21413cce2cfd8fc0708407f1821006de57d5d41c8ad67939cefc558ab3de581abdfa80bde6b33b241f104529791829650358439d0635a0b245df48d5019249f17e500559ab5950bb3eee03f023a26a9b08fcb138dad0a3c6efb129aabae6c18de5178a0e62b5983103d85815acfbfae7f5513f0,
    0x27728629dd54de80e840ad4bce9d2346df4c5c5692c54fa25dfd9ee35c240f32e0fa5a15b28291871a5661428d873cf97f58065a44e0b2252478d64ea6a31be87319ac95ec75e28cd623c5cabb3f99d52c133b9c2900bf2c65d62dffde367381c18c63cb1810c4d6d1beba9722c55065627737e6541f1e24a8b6e5330ee80e5ed6ce1426b2e23535b473063cc8f472b41588b1f39274b342044b4fb36ddc84ef413282c,
    0x9c1987d9734c071da2c2c5d5783ea3bab434ed01d504209168efe0533879dede1a676862ebe7a48bd80daabdd6a6ef5083325a4b424d5089d84e15567a00901dccb4feac07ba3ea44e34057a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch160:TileBundle
    (Certified 78 85 (cell 680040010241536))
    (Certified 78 85 (cell 680025620482048))
    (Certified 78 85 (cell 980054405120000))
    (Certified 78 85 (cell 980054410241024)) :=
  ⟨curved gateData171.1 gateData171.2 [0x1643db2695895898b66f78eb81697fb629bddc527120540348b61d6330fa430b31e113e038f388b5fdc922eef40a7373f8b36b53d7efce5804cf5c257de65277fb308721458ba4a5a71fada3c5e130d7bcbb42f2b1bec81b3503442621eb5109ed9d73ecd8099bcf36ccde419f6eb3117917d305784e23bd91cf4acd1b4b51d2244a50774384f1315a94706f5a8da404226dafdd28d7f46a246da00f362d52,
    0x7ebcf1ba1d3fad32f27dcbb27611c4b7cd08e8a2c5532545275771f872057438cc7f7c420de0c1e505dd52ad1605d8c7d432d0128f877c6269a35709201f95c1223dfc0c653f709bcdc157a07b196e3d4f6163711442ee4bdb7dbfbcd9ae6af8efbe0eddd0a58e9da658c0ff86d3058ee16ec39e8fd0b3a4686f84caeaae01456d4a4e20ba6acbe42227dcdad94d5be828,
    0x3d914aa9735174da4de65abbea1eec70938a49b91f02ece1ffd3e500f31a774c02c74645445d6f3dbd81aac6ccc3e22e12a9eb91afdafc3febab086a052ae7d70c88fb68316b0ae] (by decide +kernel),
   curved gateData171.1 gateData171.2 [0x876f0cd15faea47f78c457967835b743ef7418fcf9689d2736137f6dbb7e4a9b44f925d6134e88f842d450e27763d00d774d42523cde675796388d3df282c6ec2c6d3f7424f9caef746d87851002080d14ead73cfd556bae93484d101969bc5145e55be294bda6a8554dc8306b2f2f4a05920154d1e4207b8c2dbe410550db08d43d9cd392dc33adb257f3e839ccf8fb3a6077eeceda98a7811b6e5f869fe45fb93fca7f692cc3227a8fed14c038e3cf0fd05f0801c,
    0xa883e049ae5ccab21a9a51d7fe3a449019575f2e26907bb034ce7b910850a85797cd293a00e610cb7160afc0996f5576691c5e1ea11043331e8bfc0afbce50a018243748be54001fe9a01b0a7dfdcc0bd30ad44fb35bb09fd43b259dbe364d0193cad863f947fe7842b10230f0802025ba4eeb5c4d3ded97cdbaaa9981a048ecb70c88d243bb1ee3b1c7ecd5e6924a18ee746467898,
    0x8815ef1e45c3a5146cb2794c40ca35dedf747eae59a1b4e3f617da8a6fad96b18c550d246f4a7cd5e103f508b3c4043e7228373e4b5779028f12d783b132f9533e7054524deba6b15cce8a276] (by decide +kernel),
   curved gateData172.1 gateData172.2 [0x6e6a022d4064e93ce8ecb0346e7dfc2771c891f650d9066daf1262daacb544979c75145633af5180d2c9bd73bb0feb26798d57a37828d4c06cbc28814104bb19271c22f6c8f46d2731b506513363faaa4707d2e088b2b3b266bd0a671c832059dd7fc6a4e3c1b7a073f07c5f3bcfc6860303502db5433f8888f2ae084d7dc80a5edcee022a17eab9b3b5a25e34effe504d4c647ec513fdb3151760d72ad795ffd9df04b60ec015188016b4e07000841c3e,
    0x345bdcb98a6264b2d4bfcae5d5a5b4c2a207acaf2287db4eca30d384bf9b2d6b496e65137b71654e4e3fbbbd0d2362db516af223249729b8ab02c1ae95d9435521121fc9c0643cfebce709eaa0a63066cb58e3ae98bdced69cdf4ab653375e941ba9ce64d9d3fe404baf84b89d6a2fdbd092ca597cca9ac03c56854fee180348f4cb042a473742105337bf1078a075721db7f408e6ceb3605d9b7de9c703f85c626921843d6d9b48,
    0x2545a88067d637558da6d32819f9039793c62efc0fb305fa8ac87ccdfe615773bcb551392fb9fa86d864b91e7521fede1df297b3763b16f3a628816acbd7224c6752720e88bbc30c74eadd88ee42d84fc852c303294fd93114b824cde0db0c85dc0490ddfa1283d8c37ad6ef03ccc53ca795fdbbd6c6724c9f5620a651400b14cfb24b58e2ea2dc444f021d543a2804ca69c4f3d748dcf75c4f72a2cba8bef1468d22aa,
    0x1bcea11fa103aea501950390611d790e78fa06cbf449efa8323feb9049f1ae7c8621b3cb27e24c5cf449d46d77d541c4cfb8511f9163f200eccc52a97de3ef2f31cf54d3237f7112eb9f4d2e64ea7b205ce00b2fb6cda521bd96e76080c1d2eb132a02125cfffbd094909d058bd67d90dd1782825314a52d74a80576f68a1261c632dba5ca3623c670e7b8048b2a2403e151554ab51bac09c6420e50bb1c50,
    0x5a76b95d008bfbc063f3fd43ab61f8d93efa710eb8e4226eec6d4fe6355ae2e25cb5c42220fbff2e387b712d77aaf2f270cc912e94bbebb284c8f5cf7f109ba2a5f37c196f65f15de6b505fe94cef2e5fa449fe1ce7c04973a327f922dea54ea1b911ab818a3fac42a30b81429c8c53d0dc7] (by decide +kernel),
   curved gateData172.1 gateData172.2 [0xbeab1c4dd3f38802fc0cbb376e1e80c5a126da38ba44f97fd0e51d4850466ec1e8b61454f1db08d0f6e7b1d77a854f59f3e3297a650ed5c59d598beafd7e8ef7e2aa87fe94158424f86f3fc6586962b56b2f476922f05ea9cd6daeb5c8300cbf32f2ded8ab390bbae076548484cc6040beba86ab3c09c4c34273e704283b320ad7ea6115de4cba72ce30428aa56c21aea2a0e15a5b7b4bf9a2991904eba0658f799f0d4c20bfa7edfe7818fccac6d60110346851dafbbf26dc635cee760eb2d2948d1113077f0638c1845921fafc8500797aff4eb6448102ba48,
    0x5c171a102da033d4b650e497f1a6a2c71fd03c8c1378eb912de15f592f67d0be96f106dfe323a8f7e2953b0e9688b004176c072e91887fec888f46727d93e34564379f80662472ad750e921acd847bcaf746d544a80c8171acc51b049f8c8bb27266ae04676c33ed5608ac9f49abb15d389373b810216822a960b2977fb60a1d04c1dda1411e07e0dfc1dca6d0f2d54209adb85b2bcb9eb5d96560a1ed9b7c7f106d5ae48cfe571ab4ea8bc14ea7087ff29e705e8fb06fbd94ac2645d1b82b66b8250bcdf47f2c65397fa759609e85b91c,
    0x9f692c0de5be6fe231b546cce8ff77d05d11a16a5867d726cc8d5b534bd9e240a28f6c4d6ad81206ab61b08afb2d45b7ee2ab52fc64f473c9e2962979947779d675740312149723d25692d23e110f4b0cab2888e24af4938cb318f7edc0a07052260442ddb9b76f26cc7c50d0c13b50ce593bc5e184e4c1971e7b19a60e74877078006ac6a3c7219e2da47b0ead9cda0a6236bf2df9d5b98c20068d966f3cd74aa8cf4ac30739604b06ff6061967e2e222b72118ada,
    0x1b375585341207e9d3b24bb51d0617c0f6edcf5c6116c1c11aef10bfae0e617b24f202d21042a3f27839f6515e4db377a58075645c35b61d3b488727a54edfe33312ed4f287869c8a24a62cce83b01ef44a5838975239535a0080fc25ef6a5fc0807bfbc66ea4279ddd593fcef8a829622a1b822477ada68dc22a9da8ebdfab47b92dc1df11715adba0c1d01e8abac39b2bd2185deb762d043c785166b9048,
    0xcbf513587895e8f162aff51ca526f78d9ea355568ca06398d3bf7edf622d0a67bc05659ca1e14d018d87e26eda8a39bb4a18b12beef536f198c921636229a4807dd4f3f6b5720d6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch161:TileBundle
    (Certified 78 85 (cell 1280078410240000))
    (Certified 78 85 (cell 1280054420482048))
    (Certified 78 85 (cell 1640102410240000))
    (Certified 78 85 (cell 2000131210240000)) :=
  ⟨curved gateData173.1 gateData173.2 [0x4b28475da236f46f8d242f714b7657aaa9eea0308b828c6a02d8acb2360cdd394deac790a1860e725af3504ca9e32486ca16ad54cfa69fbf0a5a5ffd7e25491b48713b882d5850f714d7e9ec0a2ae2f93de751111edc996ad4687c89dd9e1784726d4bd9ec658a92fa3ff66bfdd416c758a1f70e8d7fdf88dba61989e9883e69b032ed042ed94ed4e28b165213b5643a2c4f8d62d2d9166c6331d9d0e960560fcc04b39d1143afa73b5f44ebe,
    0x1904f3833556b71ced1902383fd8e34b095be3798f5cd72577d16bcc114d4fd3438a6c8e7383da137cd767b14859d061f9361efe7a9d2aa5fa92d8c518d1803a4bebeb95efabd875fcc50fd2993dd69b11d2e534207efcae4110beabd12e98c8f6bc10d269776dfcbc2b4e5dec53e135e531fd997007fceaef557cc7385ed64fda29b71070176f69d98dcb464551e9c35aa6b17cc127d6c32e100e6c8eae6e,
    0x8903ae73d674314bd73cb6f4f24a32a55a09323f38970731308cd13742fd7005503f7b7e505b3290b18adab00d13440e2de07e4a2bf06703689374d88c8ee5937d3850ea0a2dd60c67fdb983d313ef3fce68b26973fa1d29b16736e66c4f445b4fd33d0420754c61b413b50b930ac6e75214d2a82ae7a26c7282cf7edf5e022b71c5276f] (by decide +kernel),
   curved gateData173.1 gateData173.2 [0x89482ad004411af0cff89ff5ae053c4edd3ea29ba0e4a48745ffe42fc06ad2d9215c8741840d69444f60cb9f9647f281963be0f5299c050f2ac022603be082df761a0197dee6265567114da38900aa35e1713470b820b0c7925d85409620d9954317b1bafd79ed737969440cdd508202aec5bd66446f87abba8dee36a4c95e4f5dc9117115eaea2e6192da1f3d1c17d588afbebe81261cdc133a0c3a56ca6e97462873a5e6cfee8f93bc253c95565530568da4da0ca,
    0x7ba8df08ca12702937358787a3af91b7413890d30352c61815f545c91aad6e7a6d43b140cc27d25750a3be9a802122d0f93425483f1117b297f24284af1673ad9e58d652d484d9b9f937f7eaa66b6f71dc373d7666ed9b2034539275c46fd8f2fd49e7c26812f8fb6da2d8d9d23aa2dbc8fb9890964cd25e31d708af09d6dbf5ea22586fc7e10399eca29713cffe246262] (by decide +kernel),
   curved 0x2bf9a166516d0e0f82b6c43ad891c219753da623ac778d19129581207e5d449dfdcdc2950f5eb6e9f0c87201086d4d30e635 0xfbddaeaa3227516bfd0de7ce9 [0x16f9f5e48490660d243cfd93e91249869ac30e35b2bbe89bfcc7e6c6082bc9691ba5fb6f9705682a50739f72bbd6647347d55c7c90c2233207c4f4c1aeb53f02bdeaf97bed87eab0af3d526f04433a79cc142f96789d948308e688810732f557fb71e70260023106c7cc2d65c23a705185f23a5c2f8f4a3719516d59d24091496a543a9aea165e8e6edc5ce8b309,
    0x106eee68d7f0b001dccc5ffb3f4b06b76d18336bbadcde5a9c18c933f2e31160711803e470142345ced72f0d562cf12f32be25c822cc7ac76cbdd45c9168f4f58aa8dffa08778d3250e4b72320bbf8bd1e41db41bf48339b3ce761f6838d6ae2ac8423e8687e320b29] (by decide +kernel),
   curved gateData174.1 gateData174.2 [0x1e4e0373b0946f61191982d5eaa0787507f5edc4aff6ca6e8f5f0ddc7c797d5352a6f07ec5d50fd0cd0c089abd643252b426902db93a94a1661f38aae8adef2405f0ed13972fc3603ee779ceec5c713cd2fbf8e0591cf9c3b917f34ccf67f89f39826cb1c439594e1de2537d4473] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch162:TileBundle
    (Certified 78 85 (cell 2000102420482048))
    (Certified 78 85 (cell 2500160020480000))
    (Certified 78 85 (cell 3000200020480000))
    (Certified 78 85 (cell 3840240020480000)) :=
  ⟨curved gateData174.1 gateData174.2 [0x6ca3225b5146ad70e047a1aa1c0dab6cf69fb1322d544b4c119e507f54e7db08dd79c71507d79ad1a21e132c90f28c21f6b98715767aed03d6740dedcc900c6385ede465bbe0d353f34decb57d837d9ff8578ba23ac77d5f963d9e9697b7e5972721feeff2cf18d4d9fc05999f4e2ffa41a3ebd34be69490326f274b9ae80e1f] (by decide +kernel),
   curved 0x2fef0bbd41ffc694fdb83c06f5716301a077c9ceaff6a9c7508e00153232c3989857a2050ce79eb832bccc392f8a02a82bf5 0x10d8de9c77210e47e531e9b736 [0x6774c7a4e37b120b5f5d0411892e5c0ee8fbbfa619b6811bbcc409ab450e8ffa78fffbbf8e758a60f85ca475361185689a1f08e1df19368d700e007722b1409badabcb39abe5279f07925e8735e2b34fa8ebf3c241df43a4b29c1c3be5e7c5db3b54a63f73228f9ceb1babceecc532489632fdde5ec37ac077d767752a5868cf] (by decide +kernel),
   curved 0x31e865efff6fcec1b466be94ecdb49025c087f53714a81aa9737ee6668908e1505250850d6c5a9f72632a1a1d5339410f7d5 0x1197456f11c293abf635a28415 [0xe120996c58a5dcab1e69af25abba54c3977a859b8f8da000fb6fac611c9dd5a580f75186d0afd0af2b7fd7b5e3d1c00639b1f12a069acfcf4160787aa2bcdc15f1507e59] (by decide +kernel),
   curved 0x36dd83f1d1526d98b067c9f49455b91d5ded4628bc28b421f9b71b18c056f2e56e55e02537ce036974460f2acef67f3b4f25 0x13094d73431e771816308d9234 [0x2b7535c530c8d580413b9675d7ef788df186c9a84b5c5d0b2e3bef9d4a3641d0883688aa6ae525977d8a436a2cff6f62d7ad60ed127af7bd2d2d02ae9d09cc43da6d27bff405ba51f72993820c68aab3c9999] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch163:TileBundle
    (Certified 86 89 (cell 6250000080000))
    (Certified 86 89 (cell 6250000160016))
    (Certified 86 89 (cell 12500500160000))
    (Certified 86 89 (cell 12500000320032)) :=
  ⟨curved gateData175.1 gateData175.2 [0x375c951e1d7248154b2be0df81eec33354868f756838d43010c9f3973f43ab331cfc1ce1f2416637f8d815b4576af0514f42eb071348ce9caf57dbd2a59025a9d24a79e] (by decide +kernel),
   curved gateData175.1 gateData175.2 [0xd272079bf1b5ef749a5c124b23a9a33e51349637aff8f608ee92680de8b3b50a1bddf1e92101b5bcf0dc9736e443843c7c9b853473f7eb956e1bca24f51d2] (by decide +kernel),
   curved gateData176.1 gateData176.2 [0x6e76c5c71a733aa49ca8eea1123a8b2d3be51294c49f0998c6d15713c3df24d18cec4ab610ae9a76c8030e0919ac5a9ec6f7cb4e5099a25dc55a] (by decide +kernel),
   curved gateData176.1 gateData176.2 [0x87fbb1502ae2a871c460e081f8e97b66d5a30aa5ebb74283a677ce0a55e554226ac5c73d6797dc8c3d233596c0cd75bbc0dcbc92be7a5ebc50a648e600e85062a9eb8610be72e206ecfd47f82] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch164:TileBundle
    (Certified 86 89 (cell 25001000320000))
    (Certified 86 89 (cell 25000000640064))
    (Certified 86 89 (cell 50002000640000))
    (Certified 86 89 (cell 50000001280128)) :=
  ⟨curved gateData177.1 gateData177.2 [0x8469b20aa021a499dc922b657a300503bd9a7bda50f106f88fdde64d42ef77c479fdaf53f6ecd57e25832ae7d6300b7365c18722970a7f58672f33d5dc309b4dde2b44466d8b09cb66c946562] (by decide +kernel),
   curved gateData177.1 gateData177.2 [0x1da868810cfcbc8e4be9425ddf7f55157c7950f99784c1b7a1f3b493efd0874bbbada4d6a1a28ee7a8d7132708441f597c03b9c5673432ea32a15fc038a5bb7031dfacff28071e570bbb933aef73675a152b1cf86cef7d027d3d10cd1ce1e835d2653ce] (by decide +kernel),
   curved gateData178.1 gateData178.2 [0x12290e2483c26f312ebf37c638b23e47c0a4bbc17a426932b041f280156be91beaa389d92d45ca1a51ccff23a9a9bfac85f97069cc5113628a100363cf954e8f5e61713ca761195cbd058169ca7a68a06f1dfefc35ddf8c8d0212fe91f6c0f07778cb943debb89cf1552aba1ad368abfc97e2a1f34393874e8fbff76172912] (by decide +kernel),
   curved gateData178.1 gateData178.2 [0x453b67fe8b2b092dbd0b6652bccf9132ef995901be19dfd809cd6033c5003b5bf31b4544e969ffd0d0acc628e6efdc45e413e1bd5224f8e27d285cee82dc82bc38330f06ab6fd0b702bbd9063c1288790045e5654f8012550ddc0c205484ba42b20d8cc13e08b8c3dfb23632e1b379b9d90bad006698d3b1f896,
    0x165f7c86d28d8b5f86fa6780886b8e1d6f535bcbe7a3ccf9e77e50f822fc2e4c93ad3b082b69456c635a5e028ab4ac15b98aad31475de9cd2176f10f1d621a3124ebb5787629d5f0a80a9fd61627c849b08951f3689dcf037c39228e358bb30006cb1f53074ebb95e1599bd2302e2cfa4f1425ee674dbc7ecf74f4f59aff5d36f76aae78ff529193d57fcf3de01daba0753dc68eb7fb261ce3b59783bc7c96bea620c3dd6aa0a212035a61f40,
    0x1dc736ab1567564965f7d47b5d5f30e11bd291bd2599b4d842abe553a1eebdf76d9d8bef52de455bdf4115ff08064a79533cbbea74e388755a85c4d10d7894be85e115f2ca952994d0ae118e36d6e12ce862c0fabfdae37cdb20eec260b50896dd29b2d9c0700dc13e9c34985f4fda54bc0dafe3c800173c13002c4b440ab94c196a73da99fe4ba226548b1ae] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch165:TileBundle
    (Certified 86 89 (cell 100004000640000))
    (Certified 86 89 (cell 100004001280128))
    (Certified 86 89 (cell 50000001920256))
    (Certified 86 89 (cell 25000002240384)) :=
  ⟨curved gateData179.1 gateData179.2 [0xdec549c8ab0edf7a0e33f12266c08b6659b8117a726ac1dae35a91041f2aac3ed53add6c03d92a2e626f7ee395360c331f8228f29aecca82024d4f5f6190e3f5311448525b2987d832da5614faa770883de60f321b09884545e2] (by decide +kernel),
   curved gateData179.1 gateData179.2 [0x188b8cf31b4deebd173db3595ac727525b4354b43718e4fb8caf012a1dd830859ae9085f11aa75fb5b9f45e7dd53e732d3a6d846556ddee2aaaf60825c44c15ca418e83ed189270801b62713d59bcf85c73a1a747e7075ee00032cb571a6071cce2af11aee11be8204188e2ce,
    0xfcacf5504d0a3a8b1fbc0757982cd8aad41c14f855b8d73c60f0fb1eab181df2bb1478282e2d4612172d77d7aef62541db6b3b2256348859ee4510d8d501d232e6070282c19a879e59b4abcc402675b9e0a7328cee4ec01160087f9547f4833f4667d6] (by decide +kernel),
   curved gateData178.1 gateData178.2 [0x4a0a58753e52370131c5cc3f1f374fef21956fbca1669b4d5e9983761d4ac9d6a5b362d6895c32df7848927872ed7cd025183577fc36fbda43b3d86db1df13a4dd05edbe3bcbbd240acbd910d9dab004c3c679868a1b044ce72f65f3291b22a703b2d7dbbede215b0fc9ab9a6579c2ef1c2e02c9c1f4f014de8e423b44912becf027b8a21de6688,
    0x9d00049d8ce473049659218fb062e1a4e3ad56a9ed46b0583aac8f19434fa192e1aad08ce0c5d6d32e2c20b92a0a65fcc8207c69e631d370a179ae476e859c0debe4ec314c28e1a4c84a231b0057dcd2e7e51ec2e4c8ac6528b2bc7821bb5d031ce7db5501e29afe0a7f7e0dd19c58a2460b779995470ae22258a33261ae5b2954ada627e7d72eecb994d26b47acddb443e7a8653a0658c0f931db0b36c361800c21c2bcc617d762d92a0b1e,
    0x1b5640ce21d2b09b3648953cf30c6c7faad8326e719a38ccad9b4424df2e4427aadf4d47ef211d9f339fe96d52f4d236626024c7cee1595e706e6860d9a0f32c6347f8b61ff2bb79d1ec04f6c026f8f289f61f7d6a147f510125b5d36111a179aa90af8280214e6c34a1c79a1cc030b2b202363cba1c3f4f694fd06cefe412ccf7c7350332093ba4b12ff0078b1e99aba2d0005ad5cd2012a6700f4c74320cba2fd927b56ce48f0e2b167763ba76d3eb2dbab1d2650,
    0x5fdd3a99103c5bd7a1d15873f2b03cd8958e733149b82ce14756d030abc7ffb80781a4b6595f29450910b94054910b4b19c918a41624c680d153d14c43c458433e15fb1ed3ee4a1e72e998e1d30c132b921c00569ae28535e7256a4929adbaf80c0f7b0a7020176232d4120f84c4c314b92bd4dcfe1aaaaa19d33e7712c0f02b3e48852184ecc1d7ad2b7810d74d89f9d15c7c344c8b03de14c9344adf75242ab506085a96b4d5f77c81d375fd26469c6ca8ecdd2edd98310b34ccf2a29b6729b8bee8,
    0x245a7665836220f38e7f26896125b15ab759fb4c1f2f0a7f5ade49dd22107a5ce3c860a399848b29562c3157e25e187fd75c0f1c306e5e7c57cb9868c6fdd4d0ca08dadf715c3fbb2a85131fbee63a8a2f91cab6147a3f42e178cee940c183a8bdc49a82e229b8ad689cc83e56b5e449ac8fc58214db79ed930df1dd02d6c6120d5c818577df64d8e565d7f851fc767d253c39a4092] (by decide +kernel),
   curved gateData177.1 gateData177.2 [0x264efce04bc56230d1ee8b005d25f3ff86f6210aea580d3709084a20483ca34d2abd7a46ffa456da3b7710760435814719b4c28521a0a170151fb04a68ddec90bff56a148ab9d13b10224d00bae7c15eadbb32fb3644f0350c9826879aa1b90eeff00dc8337f0059d14c4631d0033bc4066424d9a3b4f928dd16f1fa0d3fa27fcbfe378d4b94de1b2cc5f0ac,
    0x591d1f9edfdc731b0795b813e0cd6efbdeb369a43ba197f091207825fba62e434871865bf8acd55fb43d099e98bba503ac94a64f2fbfeaa7e567f086fcd982f054235fb922d88c235664935e496df57548cdc1739ead83b2d6933f9c83d36a529961533bc0f56dd399a85a06d424471b8af09789c64e7b4b71b83592d3131d8a392afd005c43ee98f5134a806aa743b6592697d107b35f38fb4890adff5c50050df16fa4c5f40783c14edb72,
    0x2ddcc22376796dd66090639c45509f67ac33357b214d166edb08d0dd017adf170f77610770a6a61516a2cf89f2cbc9de996f2f205688bb998200ed240e8912b6dd3f6d53434ee42ac61ae3035afc4f8cc0e8914ce42943ef28d3e71df1c31421ef707551718358b627808cc9c8a1c2954632bf9f8aef88c9f86c1e86af5dc0ff32145acd756b45826eba51fda73f64b60dbe5a6b7778c58ae4f5455e3c8c6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch166:TileBundle
    (Certified 86 89 (cell 25000002560448))
    (Certified 86 89 (cell 50002002560384))
    (Certified 86 89 (cell 100004002560256))
    (Certified 86 89 (cell 50000003200512)) :=
  ⟨curved gateData177.1 gateData177.2 [0x49ccb4b6f0522e8f6e9083f6fab2fa236d6d091edaae2d7cf05b73b898c668de2797fd05057fced89a76ea17816fa82bfc418f9812664dd8a8d0bedb2623f00f27edecb147b8299cb7745bd86cbf7dced6414c22e778a98a8535379683ad5ab209e7577bafece08bd6e455ea65b62cbeb42a1df1a49fdfe132df2050b318fee17fe59bc0392544b2,
    0xff9a5e2d2ec32a73c023bd3dc2f7bb4ed53c9182ab55856aa8732ad10d62eccacb8eb9795b731228f098f05674bdab5aac531f1c9bac16c64abff2fa8b224c0fda1374786ba7446c87a85d5c06180c77ce40217c2df25f29a0ee8c80732e3c3b001487c23b059be286c74f17f887b674366223bdeb3fc5360b95465a86df213215253a4c256980214368750d4a1d91cd053f296783dda03ae183b5247ac7b08cdc0fa,
    0x7b53d319ca0a9d96bfb6e348cbcf51405e9bffc5788123919cb5076065f3a28df461e01ba6ff619bba2cbe2c9800c6a43187733e0d146783d1a735f82876b74cc6a317e94c01a59694765e380dd69d02f4aaaebbe908d91c5dd7e30df5064dbbee84f9b0f6da4fb23a9d0dc21b9d8038f7eed9091f176a6a65c1a417b562c876c219db0dda2fdf5fb6af363b9df78109249797620fa3abee8e3779cd34d30baa9bb0594bfcd2934bbf9effbfd0141b41e,
    0x1c28669fc4830ec25feabc1aed482827ebf113766b5127963ff85b24da36939dc520cd8b8066ee0cbc17aaeee79d976cfa8bc25b1a54ea27384039d8075f60f40ce9345c2fb8cc1087c6b05dcff18182d36cf2f1bf9001649f5f7a998823cd7cfb8523b45fcfc9f7ddcc44efe37d204d0fed8f9ea7f2b79ffbd6] (by decide +kernel),
   curved gateData178.1 gateData178.2 [0x4a0ef1f3851eb7d978b537597dd40bcc59fe18829e28d2f75ee7799bc2847ccd26f1b70c39fdb0ec1e725d94aa62de4b18b76a29da877966060c39e07d87f3405aa83757e4765362396825248e2ab9058a99f1d9f79868067748229e826393395f83113ab7ff13a619ed166dd3fcbdb30d0573ec3413f8da83f41b49afa37deb2822e663db981fb6,
    0x135a4e77364e8a34f41bb1cab9ed3946fd8012a3c3c9d696a5ecd70ec0f86e911833486508be305a1c136056d4764b224577f404a8a2d25a50d4c4de614ee42b850750b78d99387a8ea04c942608701ba82bf213e65f0f1837f83e264d3988c66ae53590bea17c593dc2c6ac24b8c3c962fd9f2158c6f0c0c82da25797a5d47cc8f76b263c343fa9a017d2b0b0f5b08b58b580c2d6791cc89ca6f56ffeedb4ab1dd062,
    0x9292ec6087ead8a8ac5921f3ca14bf75315eb37bccf365fa15269bba1c49c18fe0766f86f0e4124f7888c3418d72cf61bda1535df5a329391dde80d60d72419adfcbed1dd659fca5662ef71bf8aeb124d3b18e8faa19d27a93ff298b318315b67417e2cebf778e33bbca73e29e09e38e66b9588927cbe04ebeee37453cc027552c29264aa18e94c4242cee9bbce6664d0dc515624a45a1c61ff6f8a3d8854294de0040640831b75cc0f652cb5e11ad5fe,
    0x17c94791c5a64a04cbef1b6c67b85cb69831949380ae5465568b09dcca5d1677442aee246e975811abd005392291a8deac4c31b75f3cc5a6a60ac9acf98de7b2153a21e3c322881a3e83d4d9b1a5422319c5aabd3b52f18d70b3627566958f92828d848d7a2e7f35ab0466c80df7a82253dd9d68b02] (by decide +kernel),
   curved gateData179.1 gateData179.2 [0x9d3a8a4003d917172edbfc37ca4f5a5a28f77007a966f42a926289be011a54cc0fea660a08135b17c4a3a410c0f44c2c1b0e185d9e14defe9c66b215f7ac5d4392af0d66a7a346cd64849a13f99fc633c5c9463519b77e45fc12e9badac4204d385afee1bd9e05ef7b0c571b51cedcfc26f69d13be84c82788268d86c82e96269372c1ea39b5bfe2df5dd3b45484591a2a,
    0x3271ac7fcaa0bab25a266694efe3010afd136a31b8b06b1bfb24a6196dc826a3f043893347b2e780a291c9bea43bc0e537d71b8110c44f37cfdc86b7b5d59a22302977cef9bf0ceda920aa253fcedc8ca42e75dadfa7b981c3345745fb62182ac9a4338a6858436f52fd73f7d178108c4cac1afc654c73da8d40f2d65547df7af4bc7cbe9ec26545879b6adaca53fde2ce89570158ef4ba84c4d6447296565a1572c7d247779a50754d03f1e,
    0xa976af678716cb5589595716bb4f92adadd278f6cbb75f5041c6b2a2dbf16823bee1f89675ca6725160850169807e674e080dfbf0b9f4a697d317dcd1a4bac57b6641a4b38c61305d4f5b7cab7c12289cd8f98091f8b0173bcfe406e3b49bb6cdb911c067c3ea08bfc92457b2329de4ad4373716fa8b9a0166dfdf90498537ea94ea9270df3ee36b081d432decb7421814f7c73068dd2e5b69624e8c3197a67e5a73d5dc085770aea4031ebaed5f5e47c,
    0x514cd89f1f2cb0d7e36507b669f846cd0305e1e744c90ede60a79d121a07b70996794637a52763e139ad0deedc43873ffdef37e171599d7575ca6e4e29f4ec47ae5e3fbc6c155672137e726295aa5279edb5d514634325f9414297cd383e7e7025fab7ec040cda58997f13de09b3f6d4b5f165be2765ef2b0a560ce82567dc2f7ac43bc57c5bd6a4f8655ba08ba2c86afe46347911ba0284eaeabf6c93011758021a8a] (by decide +kernel),
   curved gateData178.1 gateData178.2 [0x60be19b9a903f1538bc9618e1e4b7f6f4dbd8b7db8ec95598d829973b08b4542e5922b8923dbb757ea1136ca6a0779a783f8bed9b486142942021fa8819564eac75c013a404035d7bffe1783423c9b07d6ffb305574d05d9c451f5f3c533a30138ca8d3675e184143211671256d830fd883542b3a8b1566e3c3a6f0655f686515a1368c501079fb00724db37e,
    0x29db97b15f04855e75ae97987eb17770993516a6c35038bb87be7e2b75f7970446b496007c662852a569127b42b8a4e7bcda8af9b0da28001d855f35e2a3c94bea04ccb3ed74212a3adf27075d37042877dfa98dcc93866446a1fc130fe2ccb875c6e1b8fbf1d2c74af6cb9f7830eaa72a1417ac91fd8331c34797367ff9aa2d2956a912304b67875c4f5848777fce9b0439df4bb0eb67dd93b48637f1eb2f5cf75896a,
    0x5dfaeb75ebc8eb79f83da55304a8e49830a75a2c07330abd00aee296d883a669516c77f9218ae42732cfcaf91cb8e7d5b2147bee01d318f7cdbbe0dcb449ca26b0d06fcefd2d38d7702f4bd7dfc66b16c471fda0c0f89d78a0dd41aaff9d96a961772c8bf8e9577ecdc2043deaa815458e04f01e1cb908b2f30d90957f448b05ea7b8a82ee15619647ef41f724adca53e43eab27e2daabd83dea0e28c322d589ff99df26e4d330b816afd7c7c,
    0x464c892753b43088a21f6cd05dd8e52f7a2cfe523dd822f1d25ecd0956d89dee7f148f20e21f5712ea3686c60ff71b7c0d5f38547b9a13e2f208792b1ba826c6402d9a67c64bc9327f159db48da87c157d76632ac016fa02dc226b1af15b7804a731a6ca9de4e815f07645a86b6b7e3f67fc185a91a0a7b3a214faa7229b7abb9614a7ad7428947b82b01dac597b984036ab26283eb4315eecbcca96c2c521d0e46a75d50f77578d9beb037efa1ffb15c5dea91e12,
    0xfadf8fbb6d7905101beb03e7a88fae221943bc2da234c228566462c83558367f0782046d369c5c11c1a3e3f4634ef1e2cef694e3dbb96a76ed0b6664ddf52e14e50c3e38578ba532a5362238cfa739c3fc1b1d38c83384d37c9daee0421c2692e653d4f473d08281a52df1494b115bf51c6692712d208769b0f01aa8df1bd04b13a5d571b3b8b59c01d3c75ed540ba63c67ab79fc17a5954482f9ace36c86206115bd2097f051b426d168a113f162fc4a1841a5fc15784531899cb511c96,
    0xf578e8ee1274cb01e8d9545dc209a09aad1332d1798242cc8b7c29da4af9876552713c93cfd49112fbcb81bb68f21271b2a4f1a98ee2d8a71f108ef50e080c797ddffa7bb97df2aa472bf085f641b23c4eae35f26645045f3a2b5ee8a2569ee78d449f3ecd45bf4dac7c9ea35e1f45e420be6d23c83a16408c6fa3106464414a3100c9e52a15f41c51c62587540c9166a13c24258f19ccaee003eeeb6654be48c9413b8948122bf87536f4f08eb668d2f5ef0a45c6d73ab5d96] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch167:TileBundle
    (Certified 86 89 (cell 50000003840640))
    (Certified 86 89 (cell 100004003840512))
    (Certified 86 89 (cell 100000005120768))
    (Certified 86 89 (cell 100000010241024)) :=
  ⟨curved gateData178.1 gateData178.2 [0xbc6480dba087ed79ded059f08bf6a7ea6a92ddea4c3a62e7960073db0e01156df12acb5bf4552c46b4824b1d92653f470aefa5f85a54d3854a56de1e3dd4b327882f6739acc036ab1fc5b2a598fff47e8f278efc12818c7f7f386d520d60005dd600832338e7d7ee44c30612b5d96b6359c49c14ede567f2c8c063b43c47aaad760543dc59758d562cf2929b8b9700422609bf9f58a,
    0x263304901803eeccc569d5b84b6515c24126437ca06cc0c79490dce19edadc313938ecdd9be91aa92f21cc69d0772e695cf46f63f9676d4fea1afd7b6815a9c7a305cfaaafcb0802cb620e4fdc2b30e2116f8aabf4df4d427a1f43d8d26d2ec314aac69015f532c14a2ee04660554a97813e7cacf4a35ccd6c8c3f23916ae16ac1a7b377a03e7437e0cbd4f715b71b96c2e12e54f2edfafafc7870358be0c71a812da20,
    0x3b7c18dbe36330d8ccd4d348e3a0aac48c86cdac5854face2e487196537ca7c8d0884d2a61a1218a31956f4a0b3a230d102b7e86cb95864ab26f252d75bd68517570cb22274677caf6c5e2a8a1161af6d96fea74f91ce89f9ff4413f49c74cfb619fce027746aff4181947d409b867ecac87b3d2d58dad804d5b9e0eacff716be8c018a11177e9e5442599606fda335f70dd7e5aa17c394e7a4edad370b71fab51f8642447c7df58,
    0x85359e77151d31aea4261f2531272957fe06bd3e2f197a9256c100704eb6c1c59c3adfec4b37e51253a80206bae5a6c6cbec69ed3a581b5eb8a96d1b15d30c30654912d5e3f7640e188ca137d25d705614925a4cb48660e8c6c09b419d6ecd5f51f4f14e09c8df68b0fd80e50be7d8c74e600fdfd22ff0f9dedeccbeebec9076de04334af0033b29b8066a58af0812774e8de282f83ef40efa8925493bd0df680ae8214b303ec26bb72d27a1b327eb0d0a,
    0xd83a4620fe39f76b180dfc391a0bdd6f269ba4c18105a59b44f53f8b6274eba810b592c49044aceea7805d7888e27036d9aa638f4f24933c2b37cc493c91b18d686a93b0ba2bcb728f5cc3f98b8df9aec0042ea916ce1c6fcd9f15a5e7bf45cf38203d7a101fb6d78322ab5c871566bbf7841f3ed9ca1d93a713494795cd133993de3d9088c094038f21a2d7483296b8cb522185d73187a763e1f0f9863729e2867a8341650122f451adcad863947da29b8a933fee3bb3ba68,
    0xd8f662c9c22c915dd44f62ad12cb1b45237a0013c1491957c887cd68f70fce8e3cdd3f48e185354ac991853cb0053b8274f228a8f36c302044147d9043d3c905923bc23abc8cdb1ffba52cd2b3848ac0f331817cd5620b7f0257955b883cd9152f6eecb5be18f7bdacffd5c976a9d3d2e109466e3029c57058e8259fbb9e906315d72] (by decide +kernel),
   curved gateData179.1 gateData179.2 [0x1987177cc7c02c02c4495cdfaafc4f77d311ffc72b51e4b8667c397348f09dac5f609f51ae750a699261367e13cc825e9590585b2972284664774f642640c914168ff172f21b2c31b5ac85a39ff50a0bf3fb302f08613e4a14818c470fd86db119caaf566a46dc32bc553d1eb9ccb7df11eede3d45906fffa981bbb40975e0e3553bf8736765172bc89719bdd09f60ab392943851a21514ad0c2029ba40914,
    0x529eb79273d72b8623956cc814689684169397544da1243a30ee6ee2bfcff9c8b5c102b9347c35ecf93ed66e0bb9ff42e16a1e89732568311d0fdbf259d7151783f7b794a3820efe9b865fcd9346d2e875213804a2962339b548466c09e9ac422de7c5d7bae03509fb9aa621736cf193c435287ade8976d3a6ddd1b7b0b53ada7d8d8ca69a9dac2fd09144d5f341aaaaaae3f5a45333208abd4766572f153bdb2d63543ea404c9eeb3eb27464,
    0x811eff9f656a8f3249866a0428c0150b453fe5045274ab57c23c174a450ab6eb90efec151395efff08fcb6e4bc76b77348e54f2cd8816f2eb2bd186d075f8d3c4623fd84715e40c6298cfa6bdf5fc56a9b4050dc3c460f6eaa178c51169b2a711ace7b81c65525688134314550164c5afb62d5bc1b34fed45d2d6ff9348ee3c2f7c3bd041f8f0d429725e7cebf482abc049841a30ed822afe023f1436f5418ad76238da9c506bb4e17b5b78382f4b79b4e,
    0x481c3fa68b88e097f08a6975fe3b9827695d34adc93258bd7842af85c228f63936aa673e024e4114250e75b3bc21af1068f41a8111f555579bb5ec71298a7ef64720ed9dc4906e8b29278b9be31701bb2aef8d21eeb297b8039d29e0ce6456bacc1fc2d9113256d1bb2591cc7e23e3461f6d991aecdfcf0a91889e16e4c23ba3866ea8d956b89019788fc8509c8f75c9f6ea4c9166d442ce464e171ba1378e65b82bf9c686680141a30bbb779c68a6a92dec11d16,
    0x105161d14aa336808002a5ac09e240a7b745b503f0b9f25c0e7a9cd36ed69ee68befe14986b6145cddb47cb7a932816fb5fa4d09d534cc1fc371d46bdad8c867fad2cbc124289c467a782f4b8e5706924b8828980db76a3310b099e03c57d385b2f36eb4b561e82d6aab1225fb25a53de90b9f5d08d13d36928723e2fc62701894406e3c27a06ace6cd3f3375c6067cb3a88b0f56f92d6d3afa9eb54f9226] (by decide +kernel),
   curved gateData179.1 gateData179.2 [0xa1f903aa2c7c2bb11ee8e0a5e0db5f3994a3ccde29cd00fcf1bd7abba15b90cfc7aef6d6b8b3833501302b87aedc252dc411649e410b8868342869dcbc0c24243f7776e6c980309339cab3d9cc55c31ffc3ed6d7106d02ed2097e48e5e198d8e7fd6c7e8128ddc2af3b9462ea4f776df905807e04647d35bd167d8b9ecf4f802285f3feb0627f1b2b56c5289df399f99e8d03f553fa,
    0x16b17b4922e65e56e873bacd50500d44faed06610ffa87dae8065496607e2a636e0cb02ab47217f95d053661b4a103daa39f15d720a9a64d89cd01e69fa3a3b7a7d7931fcef8c3c532bdfcc3638bbb9abd0528ea8142201f511b756497bd96b738a2b60535f4fdbde4f3c4b776969ab92ace34cc71514ec27b4a1f7ba21d8993e6323a5b71fd57f6ea58c8b435b8fdacd396c3de1de6d98a9d74390be58f3c,
    0x235e2103a95cdc2fe62135fe9e6c3d0ea327855b5ec37b17599fc92db99a2c0f68f22daccac1f0f619f674bd4a35f038518ad471ca0133a8c649933251b33ae1ff5200c6db7c173a21f4e5006a3e33024b6f3a7c85d23951a1b6f8f45c0311c08dce11b264c72d9ad3ccba79422d811a10a041638653c09f787cd4aa54683d75b160ef5af9e83699d76dc89d8d5212ef37d979f153d37e11c85042290ff66501492ff7c,
    0x3756768d7d5671eba35458719f5c75e4742ab9ffa9ac9e2c845d66b6f4b05f8556e0dd3dff22b802efba2d90c6be1bf63bcca55f2aafa795c49b8a6762bea732c475bf63c4465bbced8e440f36f39028e4ffc277e7fb547e2bd1097f66780566b651385563ffcbe9c56477dd1c8bd198a29fd13123029eb497c06428923b3f0d6897049f02f35c0286ab738a471884c047204a756771b04ee1b546ab13e7603832f1039dfa22681e,
    0x565d74c0f5c4c2ce90d00cbf557522a0b4314316f0cb8a306c627337789affb01cac978e3c526464f84ad919418a544fe7911fc0b74064f0a174e3ea89603255d733f9dc3be1c90600d197dada1647f8a8a174619d0cb8d1a4b4b40247139da229c16d6f06d793882d130b07f31f32493fe2818ea08a08af038758f232e28d862458927e4708d99edd233915cd37a0d0c3da97a50994020a582e1dd855cb7ceb8fe68be37c4d3ac67377633a4,
    0x840085b4a5508bbed4e13960ccb7b9ccde1e85fe6842f5b02316e7f73928ce483483936445d7cdcb802c382a5bf33097c007460b629bb5018c4182748f7b5dc17bc84f14aa864f08c5ce78bf2dea08c9aebbc498b34c72e0aeafb42a1c4c90eb8ca0efed960d300abb42533cadeb8e5d0d8b75d933cae7d0cf7c81c04eccaf4de8d12f41fd94341693dcaf3fef48aa85c62007fa675d82f9e14f96640f31d6ad6aaf75031f83b5a5b2f6edc2b6b636e48e,
    0x8159ede64d938cd8f069aff29308108b43646b2537a299b119d638440f97d6b00751a768b587869b2c6605772cbe8587c94af8f37c90596df4dc8f557e478d3df1b61a3db94eade1a4957ebe69d9ef25d9c3b91b527a88997c51b33aa7ed17aa33397990fbb07f7639b365140c2488fe9ba93a221408edc7a6672ff2655af435b915a2af83ed3330ff1165c36c52f2bf0889cc71f48519457ecd78e7b56dda69074248208cb52] (by decide +kernel),
   curved gateData179.1 gateData179.2 [0xcfb1a23086ee70370cc147e2425e7206c2a35d4b2d4ad66ebb188deac89cadc2a1c0fcd3fba83decef287d32ca028dabfb2476d2005ef5530c12492ae2eb498251fef3838ad9cd0f5f6abca7696bca728c2f6ef7d8ac85177f5bd8c6c6ef557e0d14b37f6d7eea4125cb55cbed892606f5747ecd6662b103986e0e185a53ebe7bb7838fc3cd8395bc71292c46ae87e210739479dc5e4effd1dba,
    0x148fe97c6ce9953d0283a51045c917a8aafe3f9683d166b62f4ddcfc0310c7fb9c87bd1947184a441f2fcc4c630058c50f93d3c67c864a19e0cd8d58f122209f3617e3b214b5e9e786643a2de4a167f23b595cf20a78070bfdced2b3b2cbde394190db4c7dea6951ada31440cc7d2f593416c82124558bbd262f27f08822e516fc5759d3602d1f53bb96f506c9ba5ffee9b9c02210f4a1728f98978d7eb0be,
    0x16325527d2ee7d762920a0e6e03d90c3cd5451ddfaf7b9443e5a078987f83d190f0dbfdcead17e16de5ee1e8184bea11a71bf75b5a7306fb9894019ef1911e6bdd00388b366a0166b9b72d6d2f30d1cc641d7023cf306811e61319ec4b7a8fef40708c5e6062c999b5a0f668ec1c07838833249c1149c54b35e87412cefdd2c5208fadf2acd1de1c8160150bf931701721ea85d45cd3e06dedca20661f4728,
    0x17fbc4f7796261aa6f7af4564ac5255e6828cbac6ec39584dd0d76c99dc6da97c0abf104aed247199535607c249b71700583b57aa8a981a48511ebf20c2d38ff2814a21b8e2204841fd34ffdb4ba10cb306e5436535d468a84175cf15186965d103253a5f1c5287b69d437e89fc7bc2a18e7c22d296932bd09300c919a577919bc4c75b19da0861c5aa74d118cbb407e40916ef0a3a66042513f6b80bc01e0,
    0x2687b8d979068eeb46001585571e5db74b36c49bb09413595fbe27a1a7d3a7c8c3b7cf4518ed8b5d582ed0d54f500e6471b1937bfe3ca36bef2daf5dd97057243f1d810b67cff41f72ccc320aa651aed5a7f0de71262087d9151cdb9dfc6e69f3764d1f08a863fe8fb5e69d755426d6a3e56944e61a92f079489d69c55bfb737e5cca97c3601fe4c2be73f120109fefb9e649196bda33961584a84c3df9bb65bec4a440,
    0x7316442d9727dfc64bca93078934185892da95d9ca164d50c50adc208877dc83a341164aee983b4f46f3c5c721171aa87273e04b8b90d2de4faa7b44c65cdca3a69830398086f3013b29ec3a9a2d8fd4bfe93d721dd8ce1ee9cf4f77ccd8581735a201661e8b1609dfe5c4d42] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch168:TileBundle
    (Certified 86 89 (cell 100000020482048))
    (Certified 86 89 (cell 155008001280000))
    (Certified 86 89 (cell 155008002560256))
    (Certified 86 89 (cell 210012402560000)) :=
  ⟨curved gateData179.1 gateData179.2 [0x2d9b58b48c0c71969d5f407224c15e17f5607b648f1b0a1a461467ebc284a89ad31183bcb39fce1326b3f5e31098f53fb4ba839423510ff2831af64b3ff83492c9e591ce1e7dcb4292aee82d66f1948975e13e873cca2a3d8defbf2861832be31f4076d4ec07fcc9bdfbc98166860676add32a77446461680453adb2522e39c4155fca9a48b0ce2a,
    0x4faaf735d4326e4a038e2a55f52b8d71264be922cfbd7176989a211e82e063fc7142487104230307db5f29649e8ef2e39821c81662aacfe4e02900e6b078b17c7ebeb095f317beba] (by decide +kernel),
   curved gateData180.1 gateData180.2 [0x46d36063120d07448ab5d56ec0aaeeb7750f0195af23b3f16c0739208da79b0a082bcff6a8dc255dc50e07767450a7053ac5ab3274d406a631203de94c3d111eca010b80506cc38ce9de962b26322da719d2f525ec22436375c36a60c789c461a6cbaa28a2ac2842c9,
    0x8fe06ce5dd4b4fc90f99d4d2773856074052527b78c863bd661e0e6bf4dbe75f548775980a8276d7300ee8d0386ee1bdb37404771600e16b55fc3e7f93d7a38fe161e723ad033e00c9a48467c1fdeea91a4cce64fd33061d3f1e] (by decide +kernel),
   curved gateData180.1 gateData180.2 [0xe66b4fa87b62b4b424864b583534fd6a8e9a905fc7dae632971fcae88ca5e2e9a4d455e051463c80de250603ac4a9272b4e4c14d222f10ef7ecd862c0ba6d84b5f679d900736d30a2af0558714aa81864ef48fc0eec318f3f1af490fd2ab1b9da62d189c70f6cf3cef562a5ca0fc38c62835a8a3a530c3863e0bfb4508b612e6b890afba00fcae55da67441de7c90fa86cd5c94a648,
    0x5eae316c1423764aa2c4689c6793f11b3327f46d5dfe66bd284618dfc29e0bdee12d6f4d6f1bdd834b6fb5cf7a96e2ff4a7d1a15feabce6373939ee7188b7163d96a6abc5e897442bae3ba1c5c15fe5ddc883326159864ec58fdd847be3269c8162cbecfe8bc1de6c26ef9758ff1c460f5966ebed3a935dc6076c410287c08836e481009f25793e3772d3cfbea520597535e433f654e0f7783e80c00ee6598b,
    0x106efdb0f3bbce89801d73cf7fb5574a99b0f081a859928c519146cacbed80b275511836c59a885892dc2949b4deecc34b9de874f02a43bc70cc83939b8b8361dc9be6a2bf0425f830c22574f9ce06ccd6fe536d567c56cb01f01b2631397381c01829b52c240bb088bb8127559d15d5418e9d3d11d29b31eb0def9f14055d24a361495ed6bd0bd40d45d0cf5cc2a8439e] (by decide +kernel),
   curved gateData181.1 gateData181.2 [0x312c1a10b91e91aa47ae4d115c9f27c593e728bb9a83dbc7d3ad963f9824212140fbdc43bd6f1ec777d16e581cdef97d8b524c0af7b42b674c386632b183ae6ab363d8d42a6b3189529c2d0ca119344f544748e99416cbc015b592ad9ffb61a2f60197fb33df43f82544623d094e8cace698f2cdfe4ad78c240c41b954c3b99b638a8156775710a2e40a3e621c80868281318f284,
    0x553ae0a9b7714f05cb745bddba46475e5d8f7ff176d33a132499df3e002339bd066db8ff765d3b8460b8fe9baee30cf8ddb0eb414a4dece2098b54121de6e635d09387cc120bb8053b834a1c0f5c535755033a0e7728f0ab61661fb833760624622018a4de1ec32fbe73caec68b73e2dcded92a2781458658c2a9ea777de582e716ccfec634be4679ebe5d9a34b0eb881fb32c567a14334d80c14b,
    0x3fce47bc9ceb958196bcfa8b3a37f52a1052228b2d4a162d7d17c1a0d44dbb2a69a8a6d9f8b45515ae2262da05a5ce4733109449941ab49bf7e096bbc689f10bb118e0bad0107bb6e0799bb74fc964a26f300bba48d74702f55618bce55fb839b4c299cf398d7230b9719d41513f25bda250541b5b62d3c4fb2e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch169:TileBundle
    (Certified 86 89 (cell 210008005120512))
    (Certified 86 89 (cell 320016802560000))
    (Certified 86 89 (cell 320016805120512))
    (Certified 86 89 (cell 320008010241024)) :=
  ⟨curved gateData181.1 gateData181.2 [0x301e7c2615356ef718336034b7bc7f88a0d29b444d6d229754bddee6325d482b58dac742b5513c15f2cc36da656b6474eb48e94c5a4e22704ff7a37245abf069927acde3a19d1ddc55325a990c9ef167b693a655ee81d3a0c1c9180e8bc06e7e1e353bd96fe309e24111a0b07529c4e17842748463d205318fddef1b7de31a9fbac3cb9fccd9d3f51fec8d2fc57eb4bb49f99964f4fcb8ef5de65e271770e3f9ba55e873ae8dc894,
    0x6b66f2c2ef03d932ac74dd38549270491bc67d471e8b9049da3392ae02b4ccdbdf26335c011522edba150500cbae2c33d4e61b23a2cb8e20ad45f76a3693c3d43aca43d38fb8fb4e22786ecfb8bd8ef85fdfea09ba9d6125b313b83fde928711c5cbfaaa840ecbfc5d8e7ad94465f74f0da9cacc2328f6807f3655ea7018ed2020a2a35d793c3557875cea50b19a29f5229ec87ecd68d695ea7f6b789396b51d3df0e2946655ef5aad793c515037d022b2,
    0x731e5f8b1d620b9f6d1f6d4c75fa2024a05333bcbb4e5484df710e088c4cf5305c72d63688c6ae4be8c58aa0d80e014b6c337edd8165048922d04813250d065d0195396a7a17cf842422ff09882e53ac1938890fe1a4dab83cec5f8a71a0ff04dd7561af4c1b3f5c4b5076f7ff52c14d316eb75db9d5d5a642fbd626a803e6560ad03227132210c47a717de3dd1a930d138fded4f528c1987c283dc4f7015cdb826e2a8ab9c260fab74ca4799fee4cc314,
    0x7d6fb690b9c8e54387220b6d10c9b31c02ffacbc1702640a9dc6bfc9351bd5063b93248790e207e0124d7e9bdb37be1b5b80265e65a8a7e64bf66d792c67a605e13e291a30215b101c90c59e9c87ebdb98e3aac6230b0f3dc8da1442b910683cc3c73f4afdd2826a6614739b97244cd58d5059b7cfcda989010737871d9c8287346812bee696ae1b556a12e04f57f22ba98e28dbb76470c77210256250bd43f6a23774403e841373eca1f856b852f0b896,
    0x18dc365e64fb9ce16c8748261e803a8a2c16983ba1c08856b128ac1ba09ff7c226e9e9e9acf92ed387baa85dc7aacd5663dfc7f5351b307450c98cfcd34a326bc40b322fc00220ff35dba28bb41b75a26ded54a775d3b8ed910d7ef292149e84befcd1c3ee800f576bb949c8cee6f6e14b29a095f0dd7cb7ba32a256a7569f436cafb7e9ed25cb8600a97de2b84f121a2204499cb6ad6a12572c5cf2214925ffb00caa19b625813a31685e3bf4bc8dce,
    0x1a335b7e1484a93f0119ebf8ce2c344d04148fe66bf001668c817dbe4a0c0a33b528e7a0896eca4e34b2a294bd6a436584cf30689451574f79771899a230856eae556a75d03af97ac1e082cfa49fe8c800ede1590ed4475b0f636539f14b8f52804067454c7ab2467c0c242b90f7ac44b6d11fbf50b1c0bb0f4261668508e] (by decide +kernel),
   curved gateData182.1 gateData182.2 [0x302724745e86970ba281a88cb3e5b2f43c3dac8123a3e69683f6844c0c369473c8a45154265dff8ac431b5abb2659014a249b7a7a82e02bae85fa70d6bab964530efe530964c87fe73ae0751a53a3647c134b7e3bd4eac78ab53a47ab5be44d12d5b07b7cbeda7690e2d5c1995039a42021fe9be3d1c850e2280f2881371f2ef5bdeb35a863d4f548daafb11e58b95dff131ea596cbc89d38c6,
    0xd365d1c9494d308ed854c4c5c0c6b8507620b8152ca6f8e493f2d10f12f404caba35a019f8d4597c10f613ee1b010588b19c3161891044bd63333fae025642b8a05b20b7d2b7d8cf5c05b0c178aa0e918dc4a23c0a279cedd5535e1f6e748003293e0cefb88f759cc0921318a8c784c671269c45d75b892f1a6802d9347d05900ec8799f2e94ae4924b0d443c30a8f978acae7bc82108ad00560280614285dcbd853dc81,
    0x47be22df4178c29d155c2367a5e09e1b472bd8a6b5d01265ec8155ec700eb09dd5561ada1007f2d44da78fa47b555a31e6c104d9b044f5c21c2a0f0e7a53d63724afdda0743b0de7b30d22557259274b60f973959e5c391812ef104b68d4cefa5f6cce09c77e899457a4de5c0ab5578567e77e67be296cf9d50e] (by decide +kernel),
   curved gateData182.1 gateData182.2 [0x4732196752c4c9537617ac6b1ce0b97b58ae8506fd98d98877dfd906aa7167da8fa4414a5f4c616876cde725405f26c108eb9db1b38d56d983616f0ff15acd9bed9f71ebf9cbcac04be27a65e533a5a0441c938044888d61fe585a6a85968d636a11affeb41e363db1925e8abaa32427e121741590ed989832cd95b692b5fc92b5a3124e7512805c2daa442cf833e7283ef09600663324107cb59a63544332a7175643c228cc9a8ca44cf9a64,
    0x6de0afa99e8ebbb5e3213ee9d0d182f6243b7067ca11f6d8b4d286571b579f4e50fd95388a4a0c2f6dd1672e343ebd7644cfe34fea96560deed82f91674bd13d7232a2a374caafd7921a046840f3d75fff889274223e28c470962180fb6d10bd7e15f177780886383e42ecdad4ce688580c3e5013b7b38e4e9e9fc42dc065944a91d412c45f6fa5a8d94aec5b678648b2db73d330e632f469629dd019ac4d8d4b52082ec3dc989e1e1ef970724d6c7f3f8,
    0x7702122b18d0d6ca78242f15d4db409d9841775887e5e45cc1813fc28802afb8e1e8196fe9167d90b6880ede51ec06506b4fe04986424c535948fc24ec22cfb2c85820a4d86879701bca48c703bf97ddad96190c5f04676c96210954ebec15da4da0f4c09ac90d1f3e7ace857fe9e548c860e1c9627ba3097676596e36c15499616831c7744f9c58ac5b038bd0095b4e964e5fd68d707df074eb31b79edea736f8d70c3ae1b3ec04173b3532931e912548,
    0x5bc82ea40c5b32c74e4e30f8c00d2e1e4fa33131f5efe9c0edc931a9866015922e52b4d0f709a57023251ab5f554a185243bd831f9d8930c583d4815a9a50dd78fa90487bca3157d2e9664df45ba82f1b27e20a293ec310fe07b33b28050dd81b5f91dc1d97464f3134403abc21e4add5160683e277e36d79a1ecc9bd51b80783a71dad2dc998867e2be2ec7c3c7d182affac4c372e8646f8bbdf8913146d64212478bb8efc974af934efbb2a,
    0x103306da5f494aa77ba4e6e2fac7caf9d7fed462759208ba466e770e7565fbfa0dbd141ea3b4e18827a289d090b6af12b2b6bb2afc513de6e3fac9b1a2cb7043a1065f859f82286465fd33fa95b2a96ad48f361d78539486825d2c7ad78a62388d54f1cdd23ea690c68b19907bc4c489f647a4c969a] (by decide +kernel),
   curved gateData182.1 gateData182.2 [0x10ee8162f76337e4d9085fa08289bbaedf318bde02451a1fed38e238f4fdc83ae61a04fe600d3559447a3e2ab6489fefaa2278b1357d3efbd69c58a0e9e56491482178b898a2d2d389d58a9adce1870c761f59f040cbc69e7b128b7b1e79b25d1dc1b74f2eff0359fac46f15bd8f62873eb0087e4eb41c475aa90d281f8680ef4ed17985b53f904b567c9c92203df43d759480da7b810dc7a74c36251d5ad082639f8fd7e1c2257c7e20c0e11559357df68b9119ec1a1028ed44c8cd45cc38,
    0xc3b13717493951808b2bf20b876fbe9a6cbd7fc50c5c426ae1bce5bed9c9fdc7e2c42f3b86fc6e644b15fba21ab5dee3f31538f192aab4f6f088070da2ee027feb3fb5de45fc75c41ba6abbedc06c308507cf8dc2388ceeccd78bed25bc013d255330d6e1e82de83fc103115b6bef5166beba2c33cb3a5f565ddc7845d44633da273c3fef08e47e571004c7884d5498017cb34b64a4ca89fdd33793836d9d530cc18bc934a60f0482144a12c5751b2a70ade025f9dfae2e1c3e8,
    0x8c0c9e721cd5665a9889d3e1bd788619c6c871ffefdc25f6c9e0d12c2db12a239925d9623eda3ab54c22abcd2b574acdf456ce92c34e47a983130b22b0800a9732fa65472b95ecbd0f9b14be385905694c79af23ab5a7bd98ef24d71d26d5e3a802fda018d2e1bbf56bd46bf7eda9dd53d26f0be9f91d6ab483580031a11a82b763cf90ad17a2aa5a710b680a0f95cc357073c83b5341108999fa6e705b7d9530a5d8eba1b522c0282be19f649eaa707c4af79faec2,
    0x928bc52731abfaca24dc8c50a6165568afb7bd30ff200de93c52c09b9a6da90c0587285341563852a9b096efc64ca967b9a1cb35ce699296b8207088836adc5ca2cd7098d5efbfb339527e70379c8434b71c104f033cc7b30d19ad1c7326af206ff0d276dc787c51574ca9b145780ca85a9874559529a0a355bc9e2cba9c8da9812c9fca4a44065626e2012f9d20df9bfa0d92553ab936110e7c297e9300cdb29d085e60154394e25521d997c44a4a13a90757992ea,
    0x4a4791fadb2def5a6c3942a8411c2f3279c515c419875516580f559d11be154a818c787f8921da679014a1af201df2e75587ecac685a8cc333ae2ab0e9d0f4bc1eb2006be4ec8c5c270e8c575fe087248d1ceb9a7215f5c2efba36128d7de1177876fa027eab88c36cfcd1adb34977fbf2d5446a5a33194763e02e95ea471fa3546fc093340029d1ce1deb89ed3e1443851e60d7678f2340c950bf9dddddc2dbc66c61b1e7e7452e434078ede,
    0x518eb4bddd9e7b190919de07a917225e27d4185a4812e74b277646f25acb4a63c36fb593d3ac11831326d65ac2c90e061837f4b18240aa0faa2fda3dca7040f84c149af9c25bf2e29348caacec07351fac7dab29a0dfb24e404f41c036cac3d702c6a286f715d68f9cc570cb1ecca3f1b98bb82368432f06c38e5cac3d2229fa088dcefd9f6eb0f8ef0735dad264032e82e785442bcc05a068953f4dcba33e30890e82a717daef048fe87464a,
    0x3d2988acafdfe5115831d79685589783a2c5334cd3956e973b6fdb3b0b35e00d3427ba61bff6a22f5c268d659318e7bff347b478962eed691e2ddf036b9c226782ed016bd5ce8b410e7407e9f8e47bed284aadeaa786827bbe494619da8c81af36314dd9453a7d22064f6db8fd519326ee4505d00cb9a541af56bc46851ccb27a68b7697c08a0b8d65252f2f34e3bad8a9588e4db5a3df1e0e91bfd7dd4e7cf3e985984a54982df8,
    0xd2eee2ccfeba83ac6015c3ca9d1ecd61f8db7f1629919b75bf88e5351839c5f1d03c4c8bd3ea5f5c732e72ab0c824ff398ea663deb8db9d66200d58952d50fe2d8ac2c90fe8aa5c3e8b98ac01b4e2b6d8d606786bf13615f5257d7456c4a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch170:TileBundle
    (Certified 86 89 (cell 320008020482048))
    (Certified 86 89 (cell 500025605120000))
    (Certified 86 89 (cell 680040005120000))
    (Certified 86 89 (cell 410025607681024)) :=
  ⟨curved gateData182.1 gateData182.2 [0x61b32fa3c676f78a79bac9737295dd94032faa4f9b55141543f6dce3ac3203c68bd815bcd9077f1802637b9e862ac5d4cdd9853a446fc743770285d02bfec3ddf19f9cf445d69176d6b9877521258d0a91bd63d73abdc3d034960dc39ed98b430284eb3a9f165091cc5692a0c255228b2920b98dcaf7f5fa2bf2f687cc9d457dd92ce89a8fd6e7db957ff1f62d51a2ed7a,
    0x60bd3466ea43092f1b527730d01012e92a16c4485bbacd0df1eb1411a606de053b3f7df2a9d47f66585f68b11a95bcc72b59051a4b556dd9542c43e22ec37268e9c4a0889499f3d91c48332260058a15f8628b5c8a9d47d754e5e453119cd20d34192af091ab5d42170045b06] (by decide +kernel),
   curved gateData183.1 gateData183.2 [0x3e90b72a9039834d98e02ed63b815c4eaed7dabd05c3ddaf2ea8623df42ca501d7cd83a8d828489198edb6072ea99bc95292eb975a63121efa6f9f1a84e321c6641347ca7b67e375c0d1630f1de57e2373f3e49b31fbe05a3f6e1102c3b583beea679491ba88443b132df93af98ed492014c1ddd5295fbee43eb29f92cfc80633352c0e64fbbb5ddd76c08020190e59255e47ebb8d236911a4a13bf44a3837061bd37450e871734b12441a434056a37d892a3b27ca504b2034c6033bc44ce75e2dcf12dd60f111b482343cdc6,
    0x3eab7cff538b07f1551e7ccde503f5dddd77fc445cc6d31ce0f1b061d35aba20f8c12ea54f5c916b8953e90283825a1b3f52eac9f22903dea84375d6eb6806debdc4f14ff92aab4be26cfaf3043ecb50d2f99bce2789b2f82d17e30e968f64955710a27038791deb7cc48ee53121f5a8d37935f97a40b3b448917c2d4b1d335a79e8925436763890fa731f6127ba1c083e765fab4fcae63c9c3ab751466e96e1b3a96521c6e371a6f2699d5bad25a42f495216c6771ce70396e7fb2210d7a76b3c5e6ba35bd810af9d24687de,
    0x3f5f190df89b5c6902137dbc593c8e48c7ae6d0a8bcc9b3d4dfd29d235258ba6dcebbbbe40f9a2ec04ca7bfddace3e9e5f31077969fe3b3976e66ccb07cf528eb59c8ba3d2b8b4165ce9838e0988e343aa3a4042c146499d77f0ffffa54418dd219c7cff5ec189767d12b5d89ba4ed9b50c8e51662ae70f8fb548b2531bd252881ebe6a2e8945be65a50b5cc02bf0e050fafeab75a59d8121a21139d0a36543109e2470deea9c71a4f4632065bef651c63d294d49bbabf85cc6c34c246fd8eeb942e2cdabf6e27f846d8aae8c,
    0x401be2ff288d5e1466776766b01a551c7830bb90067c58179b6a31563443226aff0d5bb35afb9c19d5fb9d2eaaaf1e3a9157257f07bd503d110e903a3c81d62c58d6196446e2cfdb89af4e4c8b31f27dce34fbd4e993cefdd36155a1fcbc9bbb4e91a17e0a3d3fe672cd860cb41945d0e32114f42484d3e26d86b5af65df4c2dc9946e48f227ce4bf2d87faadd40e4570ed44b0ee94bfae2cbeebbd181c237c5e87b10ace9f5ee64778c113ddb3b798aac0f3fccb793929c11374137a4c85a7884811741d9e939693df538930,
    0x40d7e2b1d4f0a5410588074f3116d0ab829958e2d5c4085efea45e6de62ad4ca1beb234453d2ab72e5b8aaf9495aa6ffc6de7cf3cee0760b4162a889b569c236662af11e5d98f9003f4d12ff00e1c7cf7402af2a1ec2d4de157cf0fc0bba5688c372fcf772f5ca2b56e77d56ba561835b015d1bfc6ab380eae0dc435df6b0a217699007334af9d9759fada416e3ff3da39a1179c62e4100f3a7bf9812ccaaad487568781ad0386c6f67bd062783d0d5f258dbea6664fe6465a9166c37b8c86f111d837f5d351ebeffaef92cdc,
    0x423a91c7082fd068dac63c5731a9c632cfdd7deb8643205d23d9dce1a685e287c9aa31907ffe438e122d29525eaba77a229ecd32c34a722049851ed2accd27da2941a91981a92968cfde0c8fa6bf0fc0f9722d4c4b0bc6b2105fc3e49c604d1ce366059bd3ea39c171edd14ec9357b5a5fecb1fc8b6dc66d71fed177ab2611c0fe2d31298d9f4c2372f9c7b91ea6da83a784c94a68bf8e2fb7ddeb0145fdbf038a6ab7be088235ea9f9687c525b142aea36d2209637ea69d6c0f3d51a89ec20b49202c0c859453ea46efe20ae,
    0x1fb0d5cb00a340a376667e6f34305bfea1839346e9a476e60a1450775b9660f3c844120cfe7bf134c7dff5e2bb7a4402bf5ed76ad045cf2ba99386e5015c9a6ae4f728cfb516d1092fccd63db3217bda5f3d840ce5418f3b47d04ba9cf100257d41af9c0b211ae845dc77519e0d3040380a127b3a492660e3936304f2e40876b04868e5a446f3be6554eaefa903dc62eaf60cd9f87afcae450fe47275e05e0151d47391b43ef78242320ebfafd8466201dd5a385fd4189ef56f68be7390fa1311ce369a,
    0x168a065fa94d02db41284029e8bbfb7dc2f8f284285206d4160bd28cd1711dd0c7c436d574fc1c8d59c54dd2443f0a347b54fe25dd4c11757f768cc9e08a91ca6072f7e6b7a890ef3686b497d37c5f3337e63ac325a11787d6ee2b95b93a95a3fe57b7bb07f03c731e97f327d4bcad8619947aee38d657d6f95570003b5bcef3cd91a4ec9404e69a9e6095d8885a7c462644d9267f9733e3d978d87e399b483d11a43536969f968e5ad8bb7f7a1dd7437c537f276e6356fab10d55dc647402,
    0x10261e0d6fab3c0aa3de2c948f42046646c728ca2ff84833e467f040fd7dbd9d49a6317e7e4b0ae705de46c8736a9bb42ef326f62b2a98d96fa9d9e30871b85755c46cc63dc831c4d46c25f1a38c07803db782284650d74f5401f3f83875cfc23dd897fabc8982603b06fa171ca98eccf2b8d71302dae41161303bafb995c84e046e24059eee34370bad825499713ef2541d38541438fd8e84fcd3ea80ff3d376402e9c2fd71105698a886b9e5485a633dbaea6edb93590ffca18,
    0xbf8dce16abbb3ae0256d3f196cac48591b2bf73339618c2253e5829fbe464fd62f9893e5edd1dedc1f9361e52b559198ae73fd65361f2baaf16c033a3cfdf73da81d08f54bb00805d4127aca63a5dabb921abf58618dac3b8f1a9d285db1b905d4ea3c6c00d5526c60a799f5a9eb97831910b4ab036f86577cba3d043e354ed97fea56ba55dcdc0a3763d635d0b7dc267e661a0ac75fabd853a8ffc2f9d7cccf71cb4aa439112cfa9c39dccc6d80ac9277f771cb580,
    0x8989da922d46da174f83cd8409cfc283ea9048e100bbff6621aad3f3926256107d27f43739d2b8210ef56798ba5adcd4bd31fd1248e3a148fe212a703e6ef42a4e1523ae0d61ca17bc6f4ab6afae958004c4bc488a9a6b5b2f65d87cd51e1f3869151e6f92ae34395d860cbf7420a3d1e810c0bf56cba59eea861e8f7375a920fc5cf818e616fda0e75e4cc9d0bda32c365ff6f07994029f3fc3ab4481cfb18c707bd1f7,
    0x4b423ffec0cf7651b51202bb19890d2472f12cbcf724d0e739ed7a3561063102e357c17a4fa15d0bb06478c452bc747710797e6e16ab89a9a1c85152fb084d4887e4e6cbc6dd335c39f91862f85581754694cbae836e303e0172] (by decide +kernel),
   curved gateData184.1 gateData184.2 [0x1a6fbe3c72eea02e76e3a337645fe8a2356929e907b562a3d288ec1a2ce03d9648a2c1689fa406a6ebf5744ba4f71a0534d3229ab8cd1f516a18c5d6600b9f56889109da591c8fa8db8456ff1d1cf3f0903b9e62abe778a79a63f57948d2a3df356282627df1cfafa56bd6b03ab9c9399c12aa0a8ea2d3fcf5dada2c9d58d298bf28cba76fa146bceeedbdaff5bb3fe8597a5abc8930db96f751d1755bacee6fec7f1a958537523dd71a95ebb70dfccd2479a09d2d0a5cac36ecccc37752b052f19e5384a5461cbf5c8a11b784085de66e98fec3175ba279943414faaf4e0deacbebfae,
    0x894f9ff99bbfb787d7ed23b2ce45c129b3e74ef434c5cd99801320d01d366255ebeae271c0a9bc9aefdf3b2718a4b73d4b32148b8629b324b3fbf02308f4be8dd348b922dac32432855f6f92bf08d2d047cb463e6701e9df9346ef163e3fe68ec47fabf40be0f4339bc88fe8323eeac39ccee8041a70ca37595ef356680fb174ba68253ea0b3bdb7fbecef57f359670dd431a722b1a89872011560eec3828141ca0d1f08bc958575489883dddab0099dbb1f5de5a7be9bafc65f4862a1be4319b01f27282712739dd7a3b10c844abad0c01be661450,
    0x5f715aee88bb67328d56f31e2117d5120b308a1b3a2ca2c66ddcd659d968bc5d5f0ce17cd8d405b58c696fd173064502d8b1fcc89a6fa5462c3967bc64df9c987e92e3831aff3e171b376ce7b699f9dbf95d72861e3f4a8db6bc0fd22e275af73705a541c0e06641a2f3556b5c966372d9053d60e961d779b25138b76ab2e7a9d0695f6de511773b551915870c5f5af02fe5ed187f10073d9c827c4032125f187d8ff083899c249a5b02ea2218df0d905ec7167b381d2ba4bb5ff15e2daabaf17e5343ec502a75f985da3079f957cbcd06,
    0x423e47781fc330d84c54a540cdde070d87f77aaf6987aeabc97d4789b946791efb58e710b61ee45140429d58fc621bd5d720388e3de1152e09ed6db5eddd47911117c6a6d4c96e2858238f7fcf0fd1ae7bda8a2a77bb11ba0124442cbb8da33fa5762cd5a66f945e435f75c01d765adee2f5d43bd24dd4509b4ce7191c52e4df942ca43726e745adfde82ae1931f36dbde65c5a3eb8915a47111b454d1fa0852c6a912b15f57615293216c36ad5ec97accb0e35e34696712144667ab2874e4408d05aae39156c63dd93107b86,
    0x43af2ef296ad9f7dcfff81ffeca2c8bf6d3b0e4bcb73646178b3d35b59744c648a4fd0b2f0930cc724d50ee6695cc93eea879ae7b26fb3a1afb39c413cf62fc081fed7cdc11a130bf78e08dd647291886439056ad3bdc14fceec616281277888e1d1e39404c9ccb31ef2e6e24c0d01a33dad03390a26154845e9a450c30f6e99bbb86eceb01e1475831d1ef9961d4062300b2361b078ae5dc66fe53c7a3e5c0e1af0951dc5e134a2902418509acaa45d12bf567753f8728d4743eb63110281a13957d2112e5a5ce40f2577538,
    0x166260ae595de641503d0407812f4eadab9503a3b2fe15865d6914c22cf2439436f3435a213630760c1d6130828e846b9e8867cb5e42d2e8ab0dee4704e60fe5661bc049cbdf943cd0708eae6fd3603a1c4a776d22fc38361dc1900b0671891a5973dfb9bd130cb6554371e592016c72c8d1b159492a93b41d441d0d6864a59cfb7ce7a25c306fe21dac8ba6234a1578a9dd482e7ffbc60c54a78fe46f5681d75bdc8242a39f6e5cfbc0da2a6afcbeba1479748eb9498ae369ce6a5f634bd4,
    0xb4012c7cfdceaa8b870082ed0b89951cc97240ee71d5439899fc7b8394017208fbeed73ab1a994aa17fe60b568a2adc6293a4d008063ea17d2e18e168c5e8cec6e597a957d45885a8187f458975aaa57520db9094253cf7309c1ab01056a6002729c15ea989aa36b09f702470836d21626b9d09a4e56033722b1e1b544bc0eea7c0c450fb9a007ba2ce1d7ab13c2c62317c2de69babfd58cff1eb3bd3f6421b779e90eeaebf997e530897daa50db79756ace25ab7ea,
    0x22d90c6e8efb73a7cd2f45b4565e5a296d38b2e20b3a67306a798f0c189130b684863ba50b486c1e56702b39a2042412cec61de02c57397b48026423c477079b241b47d95b86e56ecea25ac166438aaac56bec8be11b4ed2b784317a684074b7f1ced0d960114826d2883cd70f04c4bcaccc670258b213fd590c2632817fe234f82d688c432ae9a3c7d3f445d1059a744a44c03252c9990182ce47,
    0xba23d807009ffa9ad5d0a2502298c853c2ad9e1461d94e92149792cadf5bf1d5473e0593d2b963d243f4bcd0a992060339612731e1ef7d8e3fde] (by decide +kernel),
   curved 0x41f0368a6f1b5c65d8f4a902fe6ffcf972a6ddad315173525c 0xe771d70fc7e8907f2a456d02e [0x42df17680922499de63b051b1ef7642773418b6065383fe966bb745739408b925367fa8573b1065d7c20d41eb774f224667e74bd8a6747bef1b22096910b5088d2436f22033c43f5a792c5067870c6bf703cb5d836211f815bcbe2f8473e83f68c878c4d9150e79f8c5da2e96b407db09bb075d430cf1a749a1d4a8f915c668c32328357b633ac43a3fc69eb051f92148e10a466e402b5c040c00ca41a27b0df70084b9047a7530174216574c,
    0x3060d48b0c2f689c759700e1ffc8e75a64c8269b9328d584a52186cc36f2b6d5890900aefd11f4ab618ee4ef52951c91b0376c70a2ca7ef33e0f951521c5c62cb1cfb30a8dee822bb780302e6a7b6265f152959bfbe9227339d4fa485e17b073fb8bd433b5136bdb8be8a865d13970c08517ba2397b4b6ea972ea130235d9603e0b779975e02ae7dfd99d6892a5f5c1315e6887df8baedb2ec06c5c0ebba306d37dec28fe59ae302,
    0x2393da77d82d3df3501d792b0e4ea438797d27a37a7b592fcbd10a7ef78211ba5acdea46dc885d3d881b0cab80be79c2303883db9a26bd5945d15e2eacd2f1afe3d1482b2e0d5b905cfc842ea1c306b25b641c3342401548704b16bb7766f0150d0f3284f427efd9c05302d2dd3789c0bffb6766a27ae8f502cdadff3ff4f6e75c8c051ebde55d8fc1090b6bd355dab96841797f206f7d94d193dfcb0b9ac9db49c4b5a,
    0x349e3afb6c0d8de23efeae19e476659be4bd001a7890680cf87586c64712af964c93f5b016cd7ee0857eb119fd2661c1f0b4c82a598fff74736ec88bd99fa82168565b8554c68e322ea3de0e508b21d2f043137b6a8f5c3b88cb730735ff8bb26fb444fecce415fd0fea84c471e971a73a93c24e934e67fdfba86333ab91ac15ed5143563b7993f4c6095ed3628c7a40615ccf77b0deeb,
    0xb91ea2263a30c73a0bfdfe3fe2c9855d2c3f7431fa729d24083187f20f579e464aa992708512078f71ea3a157d6b1a6cbb192e40882f667129ec34606de3e1548454b8453a85a32d0e76ea8b78fd10fce] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch171:TileBundle
    (Certified 86 89 (cell 500032807681024))
    (Certified 86 89 (cell 500025610241536))
    (Certified 86 89 (cell 590040007681024))
    (Certified 86 89 (cell 680047207681024)) :=
  ⟨curved gateData183.1 gateData183.2 [0x13910b543594a58d3af46e97fb3a0daa62173fba2e23fe373692bbbf0a554adeeeb7b094466ee1d5a65bd674d5c3a0f4ebb69ecf544d5fc9ca9ba940d0c953674a845f0565b4633edfee44a8c1e948301179fedbadf3ab963ed07c5178e6cfeb3f70a15bf145d8b44dbf4c5077d8546d3cdcbb29b9a6fcdfc7ef2d59d3c77830e2d372193e3dbed65d53fb265621ce2c170981563b3ff25bd253c74e0398601324f5012beff256d98bcfe27ca8df68af450f2bb00289d8e92b363994673560,
    0x9b8658ad0bd0c84ec5ae74c9993642c4e7234f33dd3602e5eb6f4e98a16110743a9ff2eb7ad75e44775b859da6baa5b5328e90de76200eee6a83d964958666fe705dbfe568e239c34d8c1961f8df553283e934f40c286e151f6b0b1604bbb0ad4649c1b5354a7b1f9bc6c3a3d6638680cc96575bb563019e9c8dea95d9dfae718ccfb5135517fdf6bc0ec273fb8175d76f42e29463f774d5fa7030c04800da4383bf2c5b8d64334285cf59e29a8ac30ce9912367ebe,
    0x4fd8aa901e12f1d1f0d792ea0ff19786959ee43abc7b17615fbd5a8a87019616cb437bbc0f7a7709ba5ee7b5f963fc42e158f0502fd88fc0ecf025d053251718004de1def7c3040c57f261cdd3b9de1a7e58ee272e3e1c8eb39a8059ccbae03a175319f05898d80ea87b5669f15bb1d1c650c2b3c05bec1e16cc82b07b8517ea61803df183a01abc03eb244d32faacf25b3380d7c32f6efaeb063d0a23e674884754fe39e5ce189c1d3695de8,
    0x651b72b7cd2fc092b3b820c7a354888fce40ed4a20c945e1f8e5f0725863be06710e678c21140f31b2fe6805b14532ddb0684392c0979a6c7575eb969f202e17046f5c1f2b1c634b37816688a83d5997f53dd83a59e34c1a0900d6b503e853c378606d9420eaa] (by decide +kernel),
   curved gateData183.1 gateData183.2 [0x2b93a6b29d69ad7255cc0bd829469e8f2d0c99dd718dc3258e55cc05234af43ef630b91689df6adcaf02a74ca575cd632c2e14d0f0c795daf08b26fa3fce8cf6a1eaf367916078fe609740fda49d38d4e1e2a33296f1c3ff928e283a437b554fad4a48d24b7490623e42e8a70ebbde90fb0cbc227e7703a2f2c7c1973eeee2904701276ee3395a41888bae4587943d0a4cf9dcfc177d77b14cd29e9699d44ff3cd5454257a46dba2,
    0x156046439d1e24c369aafe0415df28c67bf8bc1b1bdcf11b6d7aaeaaed8f8ba0db30d2cce146bb0c239cd6a6579359077998fb1e5c7983ad2bcb3c84fdfbc0770537d5321d03d5ce4632df8c9a80c8c6b828d3e69ed44cf77b2474baed266a6130de1b00fb6a6cb1bc6ba732461f08ada8ec01f2ac713f2af1152d70a529906042837866dab5f9b389660e05ce6cc52e919a66d3f289cdda5608dc73c32c10,
    0xb572ca0fd3ad13bc219215c60eb11bc64a3f8eeac0216a7922ed9813adf70ed00fbaf9e2a6645a86e424348e35cd5e82b174d15edeb205893e66e663475b0cd3ef391aba33acb93385a68273bf486d414a18d166a62f1f4e8c4336bc56f62f0e8c01da971769280c69c792255e60d4fba805fd9c23f83b108b2c318435d5f1cb81196a406c9b4827920ebb139796e490493b4d0939a,
    0x889e31963573591b0277ba159173c6854f22053428ca516eae480c17a48326db53e2aae3ad432a1e0ad983fd567c22c90f275a5ab93779609cc3b14b360f710182cefcf0bc3b0f7fbd71faa] (by decide +kernel),
   curved 0x41ec9551fe1af484521f4f89a19a92c1835d64f0ffed23b659 0xea2169ee9b9d6ce76336de006 [0x677fce641ea691d65c97a27ce6ca5b32c1e4462446b1c73a7997c01f694a633ad6f1a7acdf23aa700be395ccf07ffe10cc06e86e1765e985b71326d06a21465aa9800e8674edf4cd428a25db7f3946106575acc6cf7045a346479ced8f315f14dc47dab5d913936d25cb68013b8105a9b51a7f241938377d34441894e353cd8542b89c5d27bef1f3a5d05445d4baef370c8191c8a1338ab3a3dec67dc61dfcf088ab1bf6477425b740fc15c6c9a6230768,
    0x33e42a9382f961edfc3d442d868da1c654eda449e278a29dd8b2e36083a35315154e8c2b38a8512346372e1d217cc60fb001c51b5d9fd8f734df761cfc5bc0df0d002b4179eef982476f3bf6d61a5cda3f23c54ce9885e33e681816428ab961ff087fdf8627101c192821cb2148f839007cdeeeadfe416732f4e10fd656d2789ba216094ba9e2101388ed0151a7249c397ef6fdeb61d71f709016ffec439c761ee122bfaa24e9e04,
    0x18d4623e7bcff411e1ade67f584106b50cd17c1fcc09e8f5e3d8393e283bf972d1b9960ba47b04be8f39f61a94a28c0bf4712437665eceb94e440c7466623a5a720038cd5872b06f56d85d5c8fd09f06d1ddb728ed666e9f68eba9e832b176275a0bc4ac4993124e4c1dc78ea6d7dc08db95468df4e182087d70053f4f3ead1eb5c7f3442e5b4799591e66119f7f,
    0x7ea72cecc3e1e66736ffe6f41cac918e7b5db5f848e368380702643a477f0ad45a6ed4729db62370bef6af31f8bb7f48276e7db0a8d991d4efb2] (by decide +kernel),
   curved gateData184.1 gateData184.2 [0x4954527be1465d98f4c19ebf514fd4b997f24eec387cad552c328dd3f71c378040b2645baab3a16c0978ce3c43857048fbee119279d0ceed43caf05e6110ac20dd0ebac6ab2ca5e32dd7e057bf06cbf71772060010aafa81f6baead77fc4f7b0c78d82b70723e558ef525e51f09690f965ae7c8b777b7a839921e7a788abc952c135816ee24ad795c73ff41d5c93b3a1cdba869ec34c24f0fd16e0b473edf2eaae601945bdacf39466aefc998,
    0x314cdec212e603877db081d1a1594adc5f958a1a372e4c1ca9e735b66b6e7e0623e3ac8da75cdb462ecbb9dbaedbc70933188accda7b9301506ac81376cd93c5ebe79a1881526226aa8ab20bd991cfe2c090b444e6f56729d27ddb633a09796d69d1de1919fb9ffd7102deaa3ddf717952d47e34f8c4846dee46642a50432ecb856d477ed1c673dcfaec485740b52dbabbc2914c08b2c9,
    0xa6089e35b278e60fa7946150a1102a5fdc0373cc241133880b8f9988fa9d5fc5979cdbcf141f015775271b7c5d4cb892adc6dae5003bcbaefd7d603a236c80eac99e238a846308efc87c4412] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch172:TileBundle
    (Certified 86 89 (cell 680040010241536))
    (Certified 86 89 (cell 680025620482048))
    (Certified 86 89 (cell 980054405120000))
    (Certified 86 89 (cell 980054410241024)) :=
  ⟨curved gateData184.1 gateData184.2 [0x1fc7b996dbcd5e4b50c27ebb7489dd40237016d1bd7601f1c4aa2c7544b19e135608378236f508b3f45b352f76737a3c2916ebf08c9081cfa0cc973478c4a2c29307556b16ec39fe461794378369fae517cc126bb6af90682e6d0382fc06c2b827d9c24a2138819ad38b3c3ef4c6984676239049e2f33ef0a218d13f00dd3be2d84012fa1d24cee2ded553b04db195a9178c8e5bbbc0e79f2cd69f9f4bc18b93d90ee40,
    0x1f435207a71d16f4a58e1d6eaf5e45b835277b32e9153c266eb3563eccd45dbda884d2fde4bcf3299ba2116fad7646ce337e77148d85e171b246ecea515d9829b4cffca1479a137b556cd44e5ad7f3e63d5db921e7391856bcd85ea81f869dfd07ab7ecaaa8f10d7eb8f52b96b07151b549d14ff4219999e872c069ad070e35d410874bb39e0d73a379908a21aef052258975,
    0x37c923983949e8227debb4cf180e57d65fba4d652b4783c47c230428697e65a9ee52cea72dfdf578c66ee6e32c86efb6e8b6b6c73124cea40d70feec47bacee4b07016cd2e26ed6] (by decide +kernel),
   curved gateData184.1 gateData184.2 [0x845a74705436a0c418fe3341e1a74e2dc4b22519a85763ffcf40a61ab31b9ff6d0005b09f71ffb4cb7c6ee633c316ec1ad3b00226dba34831e4627f67c1d27cb78246845437aa70a1f2f66c45347310562dd464d32b6b5eba8e950b52cee9a91af78f36e69359d585182f12ee83769ebd6363e1d7c8d6dc812149c116b7b3b7997b7d95f5a74df9db3264d7f92505f9136d781c6a32d382399cffebe4e0092caf44af9ff9e615a20b0e1fb267fa6034e7db8eed1f2a,
    0xa630bb8f14703509ac7c204305bf7d995d58e46cc8cb1521732af75b442debe87b89b06f7983352275f997bf3aa7fa1a0284411202d59d6fe3a0a1c10e161727b7b55d9fe090a40b9555772b709fe7c8190c20dcf259a2c59359f5b2380a9040cb995c304181ff16766f435e8ee109c168d56fe5e2bc4fa4288aa59366883d656097724f94c18d7a5dfa981bcb620ff2219818159ee,
    0x5fef71019027b3dfbbc471c05f1231c582819116e0020407c5b37ce37d62658e057da83d36e45d8fc52d0b9f00d454e46ba94f47c84c69e52d06be263f56b9aa1b69c2e64d2689e2] (by decide +kernel),
   curved gateData185.1 gateData185.2 [0x1ee20ed85001fa1f8c601b66c5bbe4944b7edcbc2de3b5eccc44e2dd1c1ec49f1243e90ecc1cc985f185e1562a5ae61bcaed9b468255bd2c746788e23194111484f8ce8189a995b296f0212b929fd1b39f4a2a8c0e1c3701f1cac9cde83694527a25130594e539b50d5fb4d79f00e70b088e51e8f3daaa939f9c275bd5cb31ab74f4320188610e2640c798bbb8900e1054f542e7da46ee9c9ae2f0d0eef6e31d3a7f50295bedcd016bd7e078a3415fbecb7f4d666315659ac40e2c9aa35dd562cab0682,
    0xee8bd40d369dd4610601f3eee0ffdf12b3622cc363e1ed508463e02f678fd7315c2142693f6052ae5bfa351a956529915b88918a2661bae8f927f3f28a197a4119e9557a067633d2a08f7c9bec6cbd6c8f36214783ed4ac4c672ff2c287ff234d94191eb366390b2f55a0bf1cf2db663138e8259da25feeec7b44457c0c8e6bd11a7f403c5fba2dc1950e9d0e3be893df4ec77a20bd275c8d6ca0c2bce34ca2a0669aa4396865ea13cd9b56df26ce27f5f04e355953350c34c84,
    0x794835c1b59aad67cd6f88c427e56bf6f981acb3ba5d72e9f6f5298445b419722bf6721c7745d47c6599622e000b529702604908018917ff13cbf9b3130dd0b6eb8dad7f232d0ba80696cf1acbc80610e4aa47c50477e2e08586e0de92399c3175c027630d5d167be05da377bb2544e088e998b959525b2aaed773e9c03ecf9919f0393fcb346f18f42cfea409ef27e2e5083909f215dfad12352eed90b96068c4872c4d0c92fb706f23bdb8ba6c0129e6,
    0x112028a6f95d23c8f0238b3c05ee8eafdedd824a3b3f69356ad25d8807ace8c5c9bb093b747da4a85cd27d0ae0a5ca6ca6b86a9c01e2c493dc7c208308d3de02ee5d502eefbead99a2f5d9bf01216a974d1c419b9907a806a8f274ac64e054bf60935b1073d4fb45afd85a9cb0419f7196c50f6ebd45169ed55bb049d94d690162bb60d6ccdd348865] (by decide +kernel),
   curved gateData185.1 gateData185.2 [0x80242dcb8e4d5ed02fb0e23670edb8c1bfe31e519e5ad502e6a92c9018e5ea792e6538ce0def1ac72af948a1a40bbeadd4f879fa37474b4896b1d2d33faef52a4cc0f6693aa29a2257730d7f650e8d05954dc3bc262b8f44f84e17f5668767c5ff0113fca95e23d3d35c95cbbdb0e33b6b49cc563b55fb437dd884bdac9c82d6378d6d9a7bac0c7f8443e16d3678874158bf8ae070bc0e3cdaaeb66d66b25c62df4f2c6522f64f8e76e035d30bedb9e6c948d3d3b9f7555a7afa8455eb53c0a9b3e8c59b6a33e036c03d5dc0337ef5e666489b9b58c,
    0x14112117556d76125e8b3748b03e4cc7c25a97463016bf56ec29f26cde436025c1e52e4e91e426948dc8c98c0e97085c0fba0bfe7dc80f7b20472dfde39f0d4d720bef4cdfb2a99f324a5ac0cee6c7ec4ca54e675136a47c320add62499f408719b6d9950e0787cd154933bc689a5547508484a5ea02ca253a78c4782d820051c1de23cd7d67cfaa2b67928775d1eb00b6ce0534a7d337b666ba4aa7c3e56412b3f6dbe8786497ce8dee482953f68bbf6b5d4adb5c423663d9fc88105bba04,
    0x700f6b77be2b07dac9dbaf398dc3e4a0484fa8580502cd5b953b3b4b8e48b2c46590fa6788c90f3fbc1aab8f37a74849f47c323e3622070014dee76834fabd5947c8e85bcc759421e3549ba8c669508f06c2ce3e83188ab3ec5ce68d3d402bab6de48f4db479f620586a14869bea502a2328e02f9831f676837112739669332729a65f93d303d15f0f7a82ec7da25fe2ab1afcc6d8b67cfb5fc871b44ea458d9e8b19ae93adce831db1913c27267bf65b6,
    0x19e5c8eb35088be7ead2d12a1a7d3a7e82f0010f24482d86448b954cec8fd5d9d2f4c29eb76604cd9e870256f657b58fc7cec23e974867ed2e6a94ea937fe3186b0ac03da03f91540b0c0da57f8995523ccf17b74c4790b5dbb30466f0bb995c7db67ba6dd5801196a78cae0da2da9c0f007ca538d8b199afa46526073105e951e1c8a57bba9ced34fa5915ecd17] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch173:TileBundle
    (Certified 86 89 (cell 1280078410240000))
    (Certified 86 89 (cell 1280054420482048))
    (Certified 86 89 (cell 1640102410240000))
    (Certified 86 89 (cell 2000131210240000)) :=
  ⟨curved gateData186.1 gateData186.2 [0x4972a3f8607380bd2f903497239e715c6fc01125b8ec8b4c4f1947748dd60b849bce9b829f37fb1375148675d73ce2293bfc16681910bd22a0b0a4f291f44b46c7343537987282b9b1ad076695a8a75788dece1cf83cc506af0bc4a08cbb82ee04ec147351411db7e5ea70e56e38020dd2ed734c3a1b5092de266e786a2c0c73c8286c19053c4b488e30cf1fc3c7b675ec20e2ec792eff6f57c3f5b70138cba6594510d9be0e72586a1c7b1f0,
    0x345783cdbb3c9ce1ddd036598700e90f4da3a39a5c0d487c43529b2c4463e7e4bb5f16a9027c9596a55fce33f1eac23e973681fb2c73e8a48d694613583cfb4a0bb464f450ead98c70f2eff398ad44aec3cb6f3f8ee6a5b662e953fbae78a8f96a3cf6ee20f99a6c12cf364a937921dde01d752f5c75277439f5674fc7b9df0bb460ed723b3bcc6e439989e01e0c808714b5aa2b822f14e994e76c3025b9d3708bc6622c5327cbb0,
    0x181412ccbb5bdffed733dd9d129dda2294b5cae212fa32b9eb974cd34443b8b8e4ce3b4d65fbc1b1c860773aa78471a2cb99a7e7784a87d0d108cc85c9d49d6d8398893beb33c0c0ebff69953f319824c67051e3b366cc9e747676750af47c66d5f2aae3d08fd948d3302520eecf0128b8c5] (by decide +kernel),
   curved gateData186.1 gateData186.2 [0x5c20cce6206a7fea2430846d7f6be1b5942dce2cc65aa6f1e5ddbf8334c920c576c0c8297e6cbc72199d53db4dc0588ccf787cb922de0e5e7e933f441df3a89f742f947b5cae12bd06d688f9438092645f0e06035812756ed46dc723ac6b5fcf7f0b970b3141f39ea1d0c09a45f3217eab892cb17113c39db0a5c93b502e825e5ff3a0ee469115eb05a503a7d9525da528d79cedb0065b1045015afb964dfd2471015f914edf7b2cda64b4e7fde87ec256,
    0x794ef6ea430a8d2130ae91822bccfdffe42fbf104721466b8bf5f6131e77c19387c8235279d31df42f682b8658b451ec93b5f5a4a83995df65e0f50f7482d26b22f4fcb4ef8a013695092ed0b508fd600b97320222f288ca468901dfca1c181f2488c3c8d7861e8808429f355a9de14fd5e61ee313ae6ff0583539502f3c6ca997f73d913470a68ee6ef9209acd25cee66] (by decide +kernel),
   curved 0x46aa3d657fa7738e46d2f68e55d7056b21af9215a2767e826d 0xfbf2a1567a4351f777dfbf59a [0x20cd70b2cbec4f277413d580d8678ae9f29543e606c1ae57d45b477ae8022a5c8c0c7208dc80468c633c47765667525921bc590bad11cd3b25fa8d82e674c931d5719b85dc365b96e6a9238f4b2de6b3df49ff7fee6190fc98f2072e438d6b7eb33e5a65888ca4ce2b0b1f5abd26717cc82d59745389f917492dc55e3564ebe12231baa359fefff4e52237044208ad75adabd,
    0x3b6a035c5fdfe8f31f1b3dc6c983cdae74489aa2cd7535c6db9ab3aa0a7713ee7e69700350fe870d6f390f065fc77017fd9633cccdcb4dc05a92af0d8c0615443f94b16bf0d6a541e4b81895e4ad7c97fb716937b1a6d] (by decide +kernel),
   curved gateData187.1 gateData187.2 [0x1d9e435ef680ae0742248807da9d6f12f9190134e0c850acc1bff041fe242191f5fe93e41e2311e5cc8682fff59e2fcd4e3600d769a3f3702b9b91ce335729c59622c602354f207820a934cf720ce2fa780447d779d5dc6d4da0e1b20b350bd9e4efedd3a878089b34cb36739e99] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch174:TileBundle
    (Certified 86 89 (cell 2000102420482048))
    (Certified 86 89 (cell 2500160020480000))
    (Certified 86 89 (cell 3000200020480000))
    (Certified 86 89 (cell 3840240020480000)) :=
  ⟨curved gateData187.1 gateData187.2 [0x9ad28528095a9c7f4086d03dd7fbff649435c96317c1142e3dfdd68245def4b302cd686c8213128e3dbb8e9c5dc31aab00b2ebdc5633c133f6c49bff7a1dd1ab1f44d563589e92af7b6060af6cb0d8ff1805af98aca166ad98543e8650297ab9d947849a433d994b6c91fac635deeeb423c6e7cf3ff6150dd0a0026b32d23019302684b59] (by decide +kernel),
   curved 0x4d06afbe2a182c96dd11c8cfbf76620e36ba992899f51dc117 0x10dab8a27a1255977d87a25e9f [0x65e049724dc93d37bff19afce9ef7e007dc8a6b01a8f7de9b1b1f2519eb2a85f2c16b4a0372bf7087cc3e91d20c92a54c47786e55ee1436590bb1e800190b38e7f6d2159d25c1135d5938b16c1de47acd42fb27398e5d8f26a58b2373527380cc11e20f46e1ca120bca7ecd36ad727ee1b9455a9cebb1170ac50e0a1314c798b] (by decide +kernel),
   curved 0x5032b9979256194fad0106c89749b4fcd210056c879bf529aa 0x119994b1388cec7acd2c09e7ab [0xd4f517de1732cda51d332d2a75766da5c92901cddfd79ee8f4d1253da654d996d2918172622bca261f7236d88d794b9dc7bcea2bc5b1921c5ceeb4b462ed3f0a84de6b39] (by decide +kernel),
   curved 0x582a0d25048ce20f3f9d803aab991bb5bb306aadc7dcdea323 0x130c66c736ded6512f5ac874f0 [0x3ea560d26c5f41115c02efa5b7d3c0fdeb4061ba690b39715901b7abda19264f06573ca71f2b1f540e6f08d42e944a10f75d18fe4948a26be7745aab0a2d1f0d3b60ae6fae7331af6061a2d5ecd14c5069ca6b2e83dcb3] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch175:TileBundle
    (Certified 90 99 (cell 6250000080000))
    (Certified 90 99 (cell 6250000160016))
    (Certified 90 99 (cell 12500500160000))
    (Certified 90 99 (cell 12500000320032)) :=
  ⟨curved gateData188.1 gateData188.2 [0x8704874245e79c00a6920531d7767f02f31b9725ee991ffa623d681e372ed0a368593c2efacf5b1eeaf951e44b6c597fe3c425a9884891824a0938922b726da42b52e29fb5c6b1111d1eb714807008a10e] (by decide +kernel),
   curved gateData188.1 gateData188.2 [0xe5122cb32fc0b78643666848bb7274018a4c96f4694360d987d53019121ec6570b56e1e63dc04f86f34c84d603be90c71d8cb7d30b79f29cffd45accde5d8f1b95eeba] (by decide +kernel),
   curved gateData189.1 gateData189.2 [0xdbe805d4f6b0fadc2bda092149ce3a97983bfdbdebd4a529c239c57f5ff2c5ecb62151aa4bded7aeebf6179bcb2c70162b781a72fd71d1ed6ede45960a320ebc5c013e] (by decide +kernel),
   curved gateData189.1 gateData189.2 [0xb3e6048ba0ec9cfdd16f00998dd3bc87640d81f885f910254a2d3650c01cb9872bca9af99b92bab42fb834ef12f95c66f399d7e832f493bba88b31775ad1edd196a807853d11d2f45c23cad8d288e1ef5a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch176:TileBundle
    (Certified 90 99 (cell 25001000320000))
    (Certified 90 99 (cell 25000000640064))
    (Certified 90 99 (cell 50002000640000))
    (Certified 90 99 (cell 25000000960128)) :=
  ⟨curved gateData190.1 gateData190.2 [0x10a2ff9d8a8150db60384f6af0b1ca9fd3fe0facfd7b8a654e231d19a62031deb9b23c615d72708468e28909b8d8df7a3fe1a08a3dc1969fe6ba070ad8bf3740d3128094346de3541f3897fa19048a1b181a4d2a6a72] (by decide +kernel),
   curved gateData190.1 gateData190.2 [0x17500f525b530de1a8e839e286e1b1a5894e55f08021c0076bc927cad8b478e3ff99fce8ddc1714dc9c01dfa3cee8418d747640b6f357065c69cf749a8b755aed95628d5848ba3caf2a2c75fd90f8c4b963037c10bef179bcd555e045bae639ca4e496afe5ff0cff000405466eee4eb7d0a40101c00ddb3ee59190e725140057fb5e06a] (by decide +kernel),
   curved gateData191.1 gateData191.2 [0x2017b4e86c1a2d1f7264b434378a71974370809489834cddd8edb45f4f8ddc94f7971fb9ba6b9b67b9be1e94e1cd43442598b66654cf39949f7f54aacd05501d4a403ebb808ee396dfc7d45704128be8e6d681c16816e5,
    0x148925c8b95af47526e8eb806d1c362884ad9bb03fc7b93d4af3ef6f61bddbf7bd89386e91c38964005494172160670e28b6c0febc1b319f91c9d0b096c16935445634bdd178f5172f688cd3fe50debf64bdf81d868bea5152ef413d1eca5e] (by decide +kernel),
   curved gateData190.1 gateData190.2 [0x1e3707ba34d33ca11ecf1230628300db4410f18f62e7d242fea51cbf7420559b2dc8e9b3dcec4b61a9d0a33edca1edb8deeef475b796520596ecade94807a64c7061761ad2dc2b301e60f2f9b20c43157c450ce2587cf5af528b7d225baad2cabc70b80258e47acc3fd8f8262,
    0x50de4c9c411f4849af9c54edc21980f4c2351027e7fd109a1a9d3aed4290afb82681ce0fb9891e6decab8a886e79cf19bbe51596d15803b50c5cea74c49ae48cbffbf4d0e98c8d1e1953a1d2beacd7254acb6c59f8d5ff764d7181719007ed63f8ec61adbc7a9d5c1bef570f15644fcc5c8a0c8e06a] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch177:TileBundle
    (Certified 90 99 (cell 25000001280192))
    (Certified 90 99 (cell 50002001280128))
    (Certified 90 99 (cell 100004000640000))
    (Certified 90 99 (cell 100004001280128)) :=
  ⟨curved gateData190.1 gateData190.2 [0x26a91cc81139ff44baa6b02b841aa6b32980e654b554f864a1045ec0de0ce71919d52dc48c5d869ea4d96a09b59d4d642248d909b93479d14048510c88d971aee6474dd787f38a9b8a84b83015bccd8b7415b75df2bd658948e09ff63d6cc58a720b72f3e9f5723deae23d10447d81159c24375f1a0,
    0xc852da6342a1c81a49ab1406aeb81af5288e2c1e4b81a8d4f33f651514a71f7bf957e981dbbe74cd42736d1fcd533489d4492dabc2d5f011f87a26b10b116bacb441f880a775ac793c3fda6cef08fcf010d94b52691170f2a309e380496c68727134eae181057f802a4133d06a070ebd47f1b7bfeed4ad76dfa639fb66f4cb7d7bf99bd2f16e75a3a50d8ff62445f8ea4ec7ba83b449d43856382caa92a8f1f42d7cbb3f3c28e4c,
    0x3a48691c8239c2634df59481ab35386d40f0e21613aecc41287cd0e29ebebbeb349db72e69d00edb1d7c6a7e07b1aae216e8a6eb9656d01082cb74dad5b08b998a73f5e03c3b7f660cb4cc33a8ef249f3e872fc66f63fa965926857e264e1169225082de866ac7e06308eaa422d6a5ef375909d8a16] (by decide +kernel),
   curved gateData191.1 gateData191.2 [0x6bf98e77e192b82e18cdcaad9cccf951451e4bd84b6dcd7a18a47c226359cdbf22466b587ee50f606342ca8ea4aca2ccf80743f6ca626e7c4972d82e44b537ce03c6ab9ee67ae958a7183076f2c4ebcadd404dbdcea34c1a836bf7b15cad23cc89aa8936fceb5a881230d85ac0d2fc8951b2ec5f448df4f031c2647a7b42a7b73c9b92,
    0x27050a46447c6154b76794b681b9b377c775cbe93a6c9280ba0696af25e3e7a5278c346339974db24bac637ef3853edaa70c1aa9dbc6feac1ddab9388e1197e6e09588f481593719da1c0f59b7af8420f3e09fec27a8c322089a18b05a5b4ed8b2ad5332a28500b0bab6fe3b5cb47bb5df4ad897dc8de022c3dfb1bdef9b24da7fc25ea94662230238a1572f515185e40afeec2d541c1b659b5e24b71644baf681cc481fcca3dcfc5df81d48e9059f3a135fc92e4fa,
    0x29454bf12b74c32b27aa35ea6ddf738b42a63f589b20ecbf854f5a993b0bd73d0b2173d70942088dd78403e095e0261a7ce81d6f87caa1b3ed389020350d2ea593b9639cbf0f8b20649216d0ce122c8ceb7d0ecc6b34a4ed7e7b98637128c0ece85e1675d4d1f9abe55dadf19a5a54d4b6] (by decide +kernel),
   curved gateData192.1 gateData192.2 [0x38038feace17c39bf1a2b667b65bc3a6594c77d1770b747ff0970f76273756b6240bc1a97026aa065d80eba814af97137c07cdc63c3570ab36e500b1ab9ddd3f5af175067d7508afdd76d7e1d106952907fc0ff542471b7fcfa7883a401368dab69b797fe591c209bc6edef72] (by decide +kernel),
   curved gateData192.1 gateData192.2 [0x2816a6978c5a3e18f23b1be18f4f7187926c3dc21901f3d36db70003d426fc2e29a72c7faf3c1a815e0e7379354b41964105c9753527daa11ce9d696239ac85336c2a0804a70b8f04b508ec1d772278397a935d784f620c4864775da4dd3a90673b8be964ed790c7013120baf2343d987c372a01ab8,
    0x23565e67c3107ce98d38378fa3eb8ba680007eb08b503b138621cc532ea428f68e7c0cd971a85d75a01c96b44b73c32bf2d919269603dd14cec6b8766bf30af578b8ffe9714a8de274cbd3f6e8af2882cbc20a76a076b24b5e4090dc7bc5b7fc45f7e685a70d9b65e7db7774eed1822624ac585f3df26a3a167f161b4dd8ccc9520c33f53171991576ca26ef7f99571a1e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch178:TileBundle
    (Certified 90 99 (cell 25000001600256))
    (Certified 90 99 (cell 25000001920320))
    (Certified 90 99 (cell 50002001920256))
    (Certified 90 99 (cell 12500002080384)) :=
  ⟨curved gateData190.1 gateData190.2 [0x8355dbf9e5f9c7855e4b81f7a8fff6067604667333d72dc169b62168e9f082f33417ddcb51a669423219ad89188e542ce46f2d388815eacf813ae1cfe509bfc82b75df144f3733204ee8efc348f5a8a5e61840279f6952d3c3ed9faa55b78fbec10155cad3b676cc6cbfa081a05745d340f4d5768e5170affbec623c14016228674b54ff515855d7772e9ad4,
    0x1f75336349666040064198df3da6030a7f1d6197334693ba1cf4d4705d1d63078c1fbaba57ca4f89a50a2a026df047217dd4641575eaf73168ec3b7d1a3fd48976ab7d40691a42f061f2a86027ac1c2eaa7d4a58914f46f5f5b1f185f0815fed1549be13278e11b7cc93004b447a25508eaf1105308af2dddd9ef84ca7dac4e4bcce98ff8d6543fe98caaf026a8867eb72570c6d89d704c80e0ad9ffc27ecddc86fe80e51f4203c4f911c1667e3619d4ddf662c4f1ae4c80d224,
    0x2b9b5b5ddce43ef8d6359588404d5ed876e7a8ea52ce4e3822b3c7f1d5b279a1679ea652d88d86e98b7fee43927a0c8a3a44dadc8cba52ab3d8aca65380c7e61164211effba610a467d929b389f18b006cd47eccd4b364103f4233cc84c606b0285916a60e815606ab14fe1ae4521c23ea4f067bdfa23388d82b4b9f1d4affa6ab9a88e8eb08a5b7e114d9794445a7ca609b3685fa553b3b92fdff26912b894735b07de44696dde04ada4a49e8b303268de1deaec21a85ce95ae] (by decide +kernel),
   curved gateData190.1 gateData190.2 [0x21195e7b7f4ac08503c06f29576c96cd3f707aecf971c2b68ccd52c2dcf9ed0fece0c9ed24ef5816309d15907e218f344622393dca780351b74469cd877a57c0191990cc82a76589bdaf9b4b7b06a71195ed6c9d67c54620bedab035f53de11dba74fcf990c84f325497119f500bda061f94f1f8e631731dbe4350d8f6366c1f2fc670770c32d06,
    0xc1f91057ffa2b73983889f3aaa08519ff20b0736d3b3c8cb34b6a042cf18b88079b1d71492abfd976b639b747fccc8cf42a862683f2e37bd74eedef7bd729d528bc56a3dc80d4dbf7e9f5473b86ddf05374a8b7e1833a3724c13e4ec60ea6f5517fb7c7eacba6958433c8d936ac9ce24ce85180178a1e8b20cc5f38b92abfcaec155e9dbfe0389b8917f4020f4e7315f0cf38287bd44307c2fe16bc3aacc2aa54541cb40ce91b8084f3b2ac53decf1edabe563e386,
    0x35179ffa4d07162e65c039e725096b68e8c76bdf30b39192736e3754b466a5e4ed0fa8b01fd7e57b7657da019430683e24aae428e8676ff81c027ff18bb1d8883c022c462a221ea54c2b8cb7447dd3d8db25fa8bc084df9a03fd4dc7dfb760f20c0ba550809f6aad5ced436a5e5a40c3ec6fe2fa9d5ede8782f33155e0649d798cc61d3596d0e1e95726aa4c546fcdecdddbe813e373c175a753e3463fed399669f1cf44829241c75619dc09cf8b8d090fc6a7c215d0fb099f02124c482e281dc818b6,
    0x86aa0d12d10c3fb93377cd4fffb78d9318f081ac8e2b34ab113487aa57df8e74209c8a339fb650c3b048c63f7ce3c2e3b37a97b6aa94df0757899ff2444bedd8a67eb9839bd5e46475dcea11f243b52464c90f18fa5a45f1422758a72821d61ebab0a518532ad6d9548fe3b71a2023ec6b04c7a4be1e851ff0215454edc1454964337ec7d6d64e69989e355ccd21faa34ec3cf4bd696c1d317e31eda2c0b9438b88974ddfc5592e4865fd7fab7865f010a287d6981f42baa6f6d19e2f2a2baeb7135c785cdefa5feca1636d2,
    0x74e7dc0a71a1092ad130ca52d44203825d1c79e1f020e444fa66a6864afcf32e0496643a576cd2c43c45d85862e39d0acc9095632b98b68862359fe121b18a09cfe5afaf5ca3bb7de0655c808953c51c1408e35f050bd0f41cbfc336c9a17fc7c738c4e41f949f73099510fe97c14907a913ae00fe41da5a9bee53ccf5ebbda1d74fec8b15af6cadbe14236c26cafd17e585afc2c5b9b26babec6451435a64b1f4201d4b1aab0e6] (by decide +kernel),
   curved gateData191.1 gateData191.2 [0x5580d54d8453c8a029f041d40f6a711e4c3c85745e05fa1ac15fc0ac76694ee91fdd06849c081f0025abb547c5423cd68ed99ff4defee98d58f4e26a6f6b8f5aca7845079d1fd03e49d8edc4f9c760eb59c2ff3fcd595a6490daa1112882172b71dd46a615d97729a7fba0dc2b5405262d081ea2d84c6f1e2ec8eb273494da61d9cdcd6cedbc2163bc40e4646c879739a,
    0x1b48653c75c96f95d9096badd6d441d58e882a957562c087e2447b7dc3cf953043ad093af6dc0a7ea5d41ae6843932dbdf650583d3dac5e8c4aed08a8e2d09ad572bfa164a1c31fc89e90c5a8f1d5ff65d2182e7fc737420c4309e78fda5f1dd16a71c9ec27b785229d22b671a907c96e076feac8dae9c1a2aab4d28c0853b564b97510b1a511059b7a827ef34d79d3bbe75ca58e1e7aabc3eda1f7376013d0b4a3383138889dfa078e947d14fe419f0d65dc28e18e7282daf6f65da8cebe,
    0x3856568032263363b4d4286a48a804d9451215f5d841fc1c639063aedc797b9aabf5fb3558f78062557081951a26bab04f1f5d32f54bc9b2035a9a102605c21ba199f713c65640a3031f3d1c0e2048fc48beaeb78efd6d10a2dfacdb8803d68b61e9b03b390ff353256961710600cd2245571a0b8bd55ce6421a9226688d238b2e548da3086764f8d619edd1a9c524824e7a176f711c96607d4b51faeaaf48c22151845ffb7a90ad9a01c6de10dd10bd8afa4782e7b288771bda26713f957a498aead4,
    0x113479a5a273ff6c92e5dd5b5dd05a218451a1277440aaa9f86d1ad40de1d3b90ba6a62363ea8e235a70f75437d18db303e9814c5aa8b580f26af9464d87a6f1276d113a85b8a07bc3ed4d1cb828efeadaa5d5f97cb4c35be6d2a7ea16c64912246df758134bb55b2805ce429d6b3244c2022e31baf69da23f401d15d5dfc91fb9ee2f4f6b41ff1444765336f8ddf1b6cd150f6747b3ea73b5a346d6da1cd8232aec630ff05f8522fa4ea311bc9d438072] (by decide +kernel),
   curved gateData189.1 gateData189.2 [0x91671da0fca51e516a5771f1ddcd09abf4989549ccb3f9001d24e718e0fd985b20f8852ce96ab3f3e32a79908c77a49cb7af2129488e66502442d6950103546c94d757e14e83479beffcc0dadee6476b8afc888bcdf77f82758120a724f906dbb60131641e1c2f7a4e99100be3fb0f5b43e9a85bc80e4883be669beab9a0415895bb9527afbac4,
    0x78fb24fdac8395cabf895f28bfbec60c9d72a2c36ea401a43e04c43fac8af2efb1066ac52cadd7f9b77d08dea609d6319baff28bc4dbe38b687f78cff13358692849b0049b21829c8130c87bb607bb04f0ed2223222880388e3b682a9051362c1d1215bcfdc48ae37566354d2fba599ca3d8f6579630ba0af0f8be559a21d43943b132e66839bc2687bee76ee2a2563fdf14c2923c6c362b402d071d734a0884d98903ffb492e38573e62cb2a737e10a839495242e,
    0x266b57d6a2cad5ff7b3a852ed602a9d8c4baca2f41c8a7d29d356901f717c2fd64ba24e91b3116b6e984a413232fe7f781c60e27436024485a36d78e665ead77a5409b6141b6d4d86f9aaafb1d09ab9e9b7940d0a4d1f1788e53dac8eafb7377b63425b465ff7be31aecd157621de5ee5d7e7df82ebe7915355355ebc884a00711d637ad3d311764aaec6395df9d627de9b7c1e001b8bb15e1f04c50d9af67448b76301fa34db6a8975edc782d1d196bd826ed12203a38dcb3aab014f4f4263d836c94,
    0xca84cb301a0d81e6863103ad9b437f66605030cd8ef81481a462df3e1198a698af581f8d5bc7446bdddba152d9091f385a7290717b8b8be0b00fc2ba6f4bf545065db12cbb452d6cfa3813b3d669b507ee5893bc18cd270b101f5e7f1ff828131e29ebf6938e214c1129d70eb98c7caeaba8184e83d40f90081f8ef655b2cedd276229f9915691d6cf3ae6bc74384b6aa] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch179:TileBundle
    (Certified 90 99 (cell 12500002240416))
    (Certified 90 99 (cell 25001002240384))
    (Certified 90 99 (cell 12500002560448))
    (Certified 90 99 (cell 25001002560448)) :=
  ⟨curved gateData189.1 gateData189.2 [0xe51217cafc4b2699879cae669df211dbab768a14c96494730a9eff56b1bc1890eedc07898d9278b778793ea94fce9e02062f14b1441c8df9672007a6d18b16e7d5f07d5d6421b47b4e21407cd1280a42e79129a5e944186fd948a6827b37b7ce6c53d9574cd69a6d9671401db2a21147c4e89d3650b53013051390c12df4e6bede6970e5fef2c5b82f07eb396eaa6c2dc606e70ed32,
    0x8667309b1e6767534e85e5b4fe5e1b60617375fcc54d18291c50940332dcf3944c96ada2e7bcf1b5b3df2090839cda44179b696f75735ac0c67a946f00813c57c6ec3ccc462d1bc0c3a0ceda40638ec4bcebc0c167fd6f46e9cc52b85ea43bf8d775f3b08f79d49552910ea59fc1230476555dce63ade91f99127ebde36ac9f3f0de72727ef2e5a2f20f491c333c8474d9e814861e35bf554e2a0e7956dfc36107220f7a443163bfec056b2326efc303c237d4bb9bfeab2500abb6d4d348,
    0x267c3fce661790405c6b80feccce24e62466816bd99cf4dc93e728504f00154af8b35a4a0f78e9dabd58612fdcfa5b2bd77436638465681dc8b6a9f4340bfa78d237bc2cc8ff9847048134773a99f2f8bd3c25343b97616314d759c748034f8921658390d765d0297b1d2d47d987aa9d90ad20f2a3bd0c9cedeee200d477f135703677db7e28d05f34858e6ff2ba0e0c5f9c09d2a3903fabb98b85d2401b067c51c7e59f5b13782b3375eea1a1a9ce084360eb6e09934625bf7f62a376dab2c61e67621e7e72c36,
    0x123ccb29b829a4a5bb1ebc30bf1e883f659e34144af389145ba676e0653a4577e58e2c387471798ed6a7b8ae2d5204423e267b9d7d740eb8eb1fc4c087cb475f0fcb0725bd8cc25deac04abe40d6af0475eedf351ed01d96a0fdc960182f70eb794f38ee446de021abd52bbc8617158f26d3f59391fc2f05fef10c4509f94f9881c712f6eb6d18e182e311018671cc41563a397109a460ed818379661fd3f63646559f8baf89fa6f78561a63a568f3bed40c13be85f232086586] (by decide +kernel),
   curved gateData190.1 gateData190.2 [0x6b65a9adeb9252b06ee4a93d8a48454cb6c544627b7d464e6dd22ec18f86439e6c8a53b24d88dadd69fd5a1115649fa932de7d06aeec3aa1a040f2a9ea98de324c3cedfda5ee7438b12ee44a958ec45d04a943ec2479af00f61a8fcc1f011ca96a22eb8e20b80f80e038d290e674a6538dbacfc90b87cc50ff32e210a6f283c8580d1deb8095ce4e9a4ebb650,
    0x4271921f363a558621eb1172a0d744b9c4df783bff34d93b731c10ae5ee5d3214da52671f78dea2bc89daafa6e9c6f649efb7f111908a15017aeb9e7ccdca6e6217039bf7358986fbaf7d3c9c1ed2ce9085e7f5f45db604d02a4e97ef12f87a9acf08cb9cf5f8f48979eb0a527a26d264a1e86eb5cead9b9e93a630cb14abfdb9f20d246d8f6fb1efca9f226f1b34e994f992f66a8db0fb0a11121b86788908994ce7ff344d04128b8cc56f131bf8a4871fdec9bd4,
    0x1ca40e2ce87e4f05aed8e0f500e52cca0da2dd8b4424327ee825d800a22b5ac734f3e01ab0cdacd3d250805fea40897cb1e2a8ecaac7916b846a454aa21e15b3ea05aad6ab2a6a9e704efb3dbaf3f8fbd7c998c2d47e604f9c4ede341c2ac989874cee54d3b2363bdf8da5c91dab0f8601e45cd5636c1661222156400ae579316a3d50097417dd4796e61f1b9a641cefa8b5962cee1a1e6e6e71e08bf7291d230ff8a5e86f4a85f2d4a12e31da71b09b49173b33162edf1cd38bb1294241a207485128,
    0x3957a363d3750549cfe60426855c21c20fddef9219d3a3e607f22728c830058fe10a41d880f897c8b32388d8824f0cb6a9396ee7b302e50e2f4363f26e9d0970b01181776e6bbba6be0ccd7d2203a3a3178647c985a98951946ad7cba4bf349288da83e9382f0a798c34706462bc3b14b38ccd3e54f7d46476fd713e008cdb836470360505ef9f1949269ba6f580f676bb3643febd3008f3f6c355f5b61b4ed6154d298bbeeb02de0e6410de69d075b81bfd627e2c3d3106b0ac776cc1dfdd9c4e71516ea177964,
    0x5bca747583c38047217eff116207874677b9c47e70ddc3f3e798b504908bff8aa2d9ca9261375363880b29110b42ad3b7bea8929905cb7727250262f5cb570a792b365980d165a6b9bd63f0c69f177d23de961c909bf1631f145ba73dd3dd4bbd70cb80b8de06e1e3952935518cc45a8880c29b7df82d0e13ef3923b90c31bbe66cbef919066036] (by decide +kernel),
   curved gateData189.1 gateData189.2 [0x926d3a580da9923dd72e9bc21c0dc9f59a11d88dc4226683201056a47ee006553c06de21c4c2ed2f615ed4c488a7aa779fd7ea422b22aaeddd6e2a7812aee72a8907a53bb2114c5132c8e7a6e8964cb3887be70ee404067609772530f9e4aec947a549a4dd946d44122e6a41555cee5f2e83e91fd93663de2e28484629ab68369a153e1c157abca4ec57479ed991dba9e6,
    0xc0ebacb09850712fce4b49296d0a8d144beeafcb8c063a8081f28d7733f3dbf59b4bd3fc4f108093a7a4503778e972b17d12c2fc5e834f3235057411d2d5ec7de7acf6b1b6c5314210d98aced41e50eee785b48fc312719306603ac07f9702899c541179657e2e1a9668f44e694d4cb400d75ba495921ad17cf9d57c5f831285fecac80a73d1536f95ec3af66d4b1055955d596f1938899a34515756e673a856c082e5a6ecc43e436f9bf9fc07ec36ffe51849bf244,
    0x2c7e804bd1c242d25048667c40cfe1deb955e25a126b8c42338e76089bb1909d15bc52c1c537d40575c49042e4755aa91ebeb8644dd7fa4a481ce6c3716e19a88de6252f8dc9069cf5e52da5a0e699cdd0598015e740f157cbf4aeab0400957662221258eeea83636da3b676df97953248ba16acb01942efaacdf1d95b0c001ec980fc080b3f788f249b90b6de72bc0c7918bb4e7b7708794a5d705b515ea4ed05d2560e000fa26cb3acdf563ce35268bf5047ebd1d627bbe3cd8be321d6,
    0x1374e66d0ab208c1b391b3e8438b4a0eba009a5035f50c8c077cbb8d6eee589802b2d4d72fe4f7e3b9f45da84a08802c6290557f39a72a1d898509abff0e792fa7cce82082d92b921f41019747c5a1f26a6a7ad8b8ff8b8dae7f1e1536aae3b1c3b4bdb78db22ae6e5496810c4590057ce508668f5ff343aef925f94c767406b9d018e987fd746518f59a492409b679a30dd8c88e52c62d6b372a57380bb01faa019494c5b807c622f76ee08b08c1c59951829f2d8faf83e2c76b38f0b2dd0319cf4537f1ef8c0e,
    0x2cd41053fe6f4c672e91b8cb41b4928f58206d4230dddb026909ce9cc75cc785150572c4d873e1286047ccb58cabd90364da3b388b579708f35a125c93f50b4ae32a399d6180b6d5a320b1847cf74a37e653a2b71ef0a95da402fe60522870751558d15b05ff2fa44ad869382d019e4816f291c62e79cc3e7536a6668a9261d7348baa0915d97d09dffde0246baae4d635016cd5409dd98f22b16ff079f5d4e656fc3ae2490b700b0477dd3c5545882cfbaa3afdb490cba6d769f84b7c8c4a302081c03a459ab1196fdeb908,
    0x7a9e400d0ee7a154cac1177ba5305972bc1b8f46f215aae2646f0d94c73d117603172511f7dffde95d49b430da9a6c7b2bdac528535d2fa0b635a19c77f8c667ca846ef7ad8d3d9995268bb540161b119800059ef65cf2b02d7dced25dbc5fcf75477921d5b7ff6c8f0daa09c150c68ffd497def38e0b3a948ada23220e6a6a3e02aee874822e71caffc45e153516716b1f0506af4d5d5ccab70fe65bc1f9e305f7c27e12e245bd3a41f5e1f79baaa1d349d44f796a6cfe5b4647f603bb3f8f14e663932fc2abd513490295f22fc6bf8fe42aabc2e,
    0x2050a31fecbcef9bf43f81a3f082202e7e9bcb14d1a0e8714e821d81277a4fab8ddca9958b05bd6d9d94c70ed560a5fc9ab9e8e02dd05c20aaef20022b29b52dc71f2eecfd3e5933f94b2a1646a4006a09511ff7d4ce0d58fbd40b05b1196095edafc6f72ec1c82c9513e1473dd6fc2606d47d9f368ada1442962787dbca50a82c44ebd5494dc4d8c53a8fff65ad28f93d5a46e88f0d7837a229768ef23c2518e626ca] (by decide +kernel),
   curved gateData190.1 gateData190.2 [0x92ad1a1e31148e2c9bb4b2e8cdd2f7aa5c314d95f47df065034bfa6f7b9f821913dba62e29bea0289beb4899730dad0f4d38ba37c3966df5559bd2a13eb299345d7f130823bb51e0f71aa1cd41fe84c20d3079f2f7472d4ae0c838b288e7291440492bbe7de369be437b6b0665cfff6d9b09e5732363259eac27de2de524d52c956b7077b0f36ffa6f1746e119fd9473f8,
    0xc195b9bddee04fd918e7bf0b2c72566955fa6850b8cdcd570e3b3c2e39dca422b5e0b2150f1b11e0c373a437683970776c90215f0e161b3cca6593c6ffca3ea074ba5cb3a59b724c305557408712a10b256cfca421024be06c2abb5446e72295344914a0f25a8088236352f20364d2bc3aa96d47fb55701fe80a287a851d1dddb91a34ff2f826c764e37321c23008901edf6cacd6ce2137cad41628c4a2623b4b8e668cb973d07d9db21c34cacebcd238c42ccdd5ac,
    0x43c5782efdc1f9c4cee7c9b2f736d80a4bb07ab97f1815a1d3d759146c54be685501b09c59549aa3502313a8e34b1988190177a5d9d4894682ee2cc14d6b50933c0cb19fbff09a9b46b3aa22245288f1b41c645d0b040acce9aceda4f93b73af854c0cb797461e603ed3e8cd0cbea0d60fb781648e2f79c98cda08b61a84858f0f8a3b51bc29bdb7142ed594d6378a8fe2d8ef666a960f256d347720c3ff41c32a01a8cd47025e75fd60f34500695d8214a9a4bdf9ca2abc18bcb0a251b4,
    0x187c855d3ec6eae94c00df8e5293a884754e6fbf995884390d171fd3b7bd9cb358cfd67fb32d011fdd10c652f9ab6fdece11e567e91742a353d85b539c34c278994bde224ad108d28973e00713bc1963c5b8bb9ed452258493f67ad23ccbc287b195e0fc0489409433715f951d07eb60972e678bf2fc326301ef60ae44b40f506d83abe4bb64f65b02c303a942bd76837127d22250b56b398ddaa2fe5141c957b573b389918e7896e80ebbfc6f8bdb23d7754664792520fc63a24ecb6c93e4174f20990d945bc7e,
    0x364e287adb384a31a40af7448382c176a20e61062ae085775c7fad3670114ebbda01d63c42ad3fef5d7b25df4fa92b05972c5f2ce5cd82e5478c90f48cbfe08ecc4dd5f823fb9125c1ace9f4ec4127831c7b4f15104d434bc027adfe0d40a3981ab05c11c7e21aedcbb92af0dff0a8d505f8d47aff2d6dd08706b48b46fcf9eb3e4b3d514d67b76370f53fea08f34eabb23d2bfa41c689ebe63a6f3d82671ee7f7301dc6c1095fb69d71896099e35e5d6952f945299050df3a8e8ce54bb8295a81fa39436c1b475ee4940380,
    0x7a65b2f34b7930c6d9efe73382b9ea3c5ed1c44f2ccb321bcf1008feff40dca324775492ebe85f54863b61a60c70debca8d71e384d02cfb66179d6f8d033b07455520db8bef12d5a774f2b1d01aed0cad46c2f099d5276e40ab18c992f735b44d0c78ac83364e2a8a16e4ad0540ec9406c135c67279ba06b041e17f7cf7235418b47688c902708dfdfd081d8a752f3c72] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch180:TileBundle
    (Certified 90 99 (cell 50002002560384))
    (Certified 90 99 (cell 100004002560256))
    (Certified 90 99 (cell 12500002880512))
    (Certified 90 99 (cell 25001002880512)) :=
  ⟨curved gateData191.1 gateData191.2 [0x92eab14db00fb81e368b586320f8cd0f18243ac1f459fce0763829c7955b973f64f7a5d63ed86afc55332039fdb9a5cfb95b06ce48b80cb7c72c934689bb170998ed49de4130978f00c1f1aeb2b1618dcc87824bdec942c93cff1812d9f70087262e99583ccbcf9f40101f3e0f78f5de5cb60c4b9ab50a1f68e5e180df24b04c2e1867f7b539b84355310966f13437ea14,
    0xc239f716ee1eac6a9e33c4302cebdb581f944aa7aa3d3232334e38593839860af2d7014977880dba6781be6e3b127327f567411b50482e0a4680a09695a9e713c919433dd50fec78e9615cfd03c266ed1d0d76efb458a89dbf197cac6901728c6cc5f605e3e242144ca1364ad699c1e569fc53da64c8b89132a934ae2946c8c3f1f9529a0c40835c256fbd55507667995c14fe998687c0c01b441e7d6c0eb95d0176dc9a471bc5124958e6785d803f5145ee5984daa,
    0x5ca0d23693a2b36fd4955ca105dcd9d8a20f438d0f3772adb360983eec0b009914e394533509fe7c0a675afb720f3fc0e0c2459a4a18df7fe63d2777ca365dbc4b5df34e74c9bd22cbc9c7a94636b4946ab9b438f6cba6b39eef11f9f09761b6c5a7532af41878aebdc79da5ddc7b13d64d44b2794ec587b347c7d51aa210d20feac1d36f068eda427c65adc1d1da5702ac80d5ed1db418ce296e0569d1e3f1c227994fadada9d689c8e73782435e40681e66d81f2cd94cbc2386f128c98,
    0x1dc5ae0c662b10b443ac9f7eedd4dd61f6a41a13508d1c2cc846b137ccbd84e79fa341fffc61a8a6d8ae233436281459e8b9a87bc2d492a77b098132982d488108a110be0ffe18c1bdc2da56a1d7cc274912ef9ad1e78b6344792bb0e2dd4bb1c397c0a2a7ef7c408499e8b63053f5606391ec94e80372649339c05b630bd1ec7ccc8936dbe3176486ede0c33bf2ae17cba251c373efb173a2a16e027527cd4be7b5509f094b9bed6d0edff88698d31319e3e80ad08357ac26bb709abfb71d617bc02bca65414d2,
    0x40e35aadaf4a543dd4a0f33f5cbb82011d04747dbe399acad19be00b4c3b24ce52d1f2a2a03adea2431386fcd51100b3408dc99048947aa50986e3c3c2a6d4ab0c7739a79bc6c4436789a522bd4701e02fc0a5df7f984fc6e047cb63f7f271204b6c9b43e04bddf6865f2293968ec212b88251a4b9632c90a4f5f6dfee93f2606cd003c085fa23b5b4f8fa028a10d7b859f7f4f9bcba8b6fd8bfcb1c8e042ab31dfb2200fec7341b1ee88fc47e8af1985fbe44bb5493327aa97a089a66af6cd683f2de19f8b58d7b3e33af60,
    0x739d2e439ce6918d1a82a5f1775762af6a92a4d05b9022500fe448aef104d87642269afea8170ca098a342964973cf6fe94023cf1beac420254acce11b3b121c9d42c0734cf16233aeca48ca2170a804a3fe20b890596d2c88489451220a5093501904eae7223b023bd572ffc2b3df33b87d78f30c32ff65d65a9499d9574448c880c8250f2d83a538e4693ce13018f6036c1865b9bb09b4bef19cf7c9ac843b24d704fd7dc599751fa839dcacf071bf47fd0e577987a18c8ec2b330bba1e6e0cd9d6f719e199f4207532fbf44712446c,
    0xd1a87cae939b4c066c335862950772ef105f28d8f3e98adfd496f49673a15a035bb94bad614d44f00eee4e74dc5f02af3416430c96862cbb7088667a53a4a6c8f94554c88e1adebef4a2ea4ce5f0595e0f39600d93af3274e3ce8692e5d5fac57442c6828ac07f82946a78be9dfd664d3aa7cd792ba41946b445348a35457d9545269f82e6a2135ec664e29c84b096505b8d9c2a8f28bdefe9db9aa5fc3e533de8258c2cd3e0be73e03984ba2327303d342173fd52] (by decide +kernel),
   curved gateData192.1 gateData192.2 [0x1ce60c8a7e85fb680d9ced75985f5c2ab9fd1c5ad01997a2b9cd76925fde699c7f0f1e4f8b0a5047a2a3268a199b6209eeff52b8b48cbb3b02343cdfc8dcad295f9dc504b138fd41ade27bf5c736ef38d4121edba6c05da94499be315d242045700822d0d2bb5ae6c5125f0b221654fa390a395308c188184d8529d1173705a52d83fa2882e2dbca826909e2885c803ef0c51a8de5800764efcddd04be45f4,
    0x1a27a49c13bad95d9e7045d956b05e03b83deb0e378dcd918726b39689bc378948c2c2e39513d9fd185c0c4152dc2024245b274478029517fa738b3c672f30c85570a79becfe4266d69194d5a4f0889ce5410018233ae9fb042855598f436d93b6231539dcf2693ff2adf9a02933378924ed36b8778db273549fe226f61027a3438bdfcf9397bf2d585f7b74b54ed1ac620aebc8e3f1743e9cc41bd591551d2670b84dab134152ffeabcc5215623225bb7192630dc93194cba0d4cc4f54ec2,
    0xe89bc0f635ed38fa4de906a474576314d531246f3824b871d2b33c8e5ff6581ddeff3ec3a99d6cd540410ad1f91dbab1353aa8fe752863a1d0f8d16e6476e39aa3183348f608ff5efb5dce9e535c95ee53ade224d6e7ba6fa5121c2b17b8753629054724302ba98dff00bbbc4d1d3b9a5e4ebecb3bcfb7e58e81e8b4252bb63860019f7925c9616b35c4456974487f0e2ade3eb23449c93b0f443954f57b91f469b0c9250a87ea42a67057e8694c3ea2e6b1bac32bcff8d7eafd14b71667f05c6b598,
    0x2b0e9ad0cb61f2f09a326065abe13f45d6746e50397df29d2ba9a371acf161f2bcabd5db7aeb9ede9affb3e439a8eba9ad4a4fe5cff98590a695aee7f6e26a7d693e328e0a68f407e4dd033be1005d50dcf79d7d4256b57f2b9d7798abd2cdd598867120dedc8518340e1287c50a4a1f3f9edd34345e8219197017c0c2fcfd3b9ce3763eb7a4461ad6c44250405a1b7f70ba8756f638ae465834cb3820f40fb337fc6da24d96f8c24bd00fae43d40f653ac8495cbf0d825777bac17401336c7e50e66e9b694423c,
    0x5a7b6401377bba744eb432ee5dfee460312b2a7b0dc2e2f5f0b6a6a945e2109a5e7fd5de5b23b968926859b6cd995f3b9febfcc303334d78462127965aa1dfb3564c9dcd600813c38a4f7a50858e5c083c12f41f53807b51271751221cdf6b7cdd2fe6de829f069257c06a905e78bd0dc3e1d9573c50f52ff090106da00459eadc21bdba9299c7253af483e984ce6fec2018d85ce8c308b638e89f381a3cc579d38ddaa616c7510f6871ed4408d86a8703b2e695968915cfe891da27633579792fca088a9f78849c5a5e949c,
    0x9eeac75f8a38a8ee2e7a73b18aa24f7ff82156f348f30ba20cf53a917d6cbe9c4b10f5b4ffafb66564ea2ee4a713dfcdec8ac8c44fde2c2c2bd15c5fe2148fff6c5dbf98a3f9f7db741318fd3ae989ff9acf89419b914dc05fe9e8bf82cd6227e614758d34afa9066bcff0a558682dbc1b26dd043d3d758dd36d5e62e93158fd3127d98441dacfa7e45acd0e7584c1341da6dd73a4222de1a09880c75160b6245589f6ca8dabacdf34dc8dcc7b20e96086917335c54310b0e4921b67095065cb5901709229bf697d6378b2e661742412c,
    0x16d87092d3ce2228273e5a90e73f5d9d74dade99c393a6b20d28c68dca4cb92823a667690044c5e47a438c8f3e2c1914baada628e904c2c12dbb97f9fce240ad04fd44d678ffb2f0974501a54a5b9d6df80658fbc5d568c4be61b44146bdc0a5491639a6101051127e66f766ef3f2c4ba26a39046c4c301800c6d644bfc42e2f816144521fb1cb328e2e8694d99a45050743b2fa92e358b6e5ce05f3d841503443b3e0b3ae61a62798b0ccd2960d00602c04c74b75024fd6d7fec5b639d786dfd4217a753ab7e0528a3a70174ca350d3133fbb43bd26391e429e,
    0x4b67aac5ec5ee98b8460b89e79da58b4c00d4f9120da0117501b025792ec18f83f2cc98cf096b372423a7f7dcd579937aa2cfc0de90986c9fe5adce8a46d68b16066b1e7aeef675afeeb10e8575c842aa931cdb1897c9f191d8a44489fff067b2b7d4fc469be8eb15b756ffa098dfbb8c89b1915da34784c2c64d23501dd45b93013e19d64ad9532b6704d1872f4528b3f9d02c2120d700eb5676b20e91d6e5475062d1df3453387086a434826f409b310fae4865eb7621226a45216c06011bbf6fab1760b0b3f062b2dc579added6d9045cf88aff84757d457aa5f649e7e28f6dc93cc37d69990,
    0x57501e921711b8d4495091529825ed4390eb750a2be43eb0b7756200829902dfa89a773f84bbd1dc95f90abc14996d5859eb46f6038bad57fda278603354eb1371576473ab8d8e5ae2c8c6fdfd16c720333114264c56e13e95d01d3e6fc159b723206761fd405e5def55db10c1eaa0706fb5ae2e5c49b888b1c7484ed6df725e4de4563726937581784fff74d55d048e2b92b9ce78c4521a97c9194fd050be21caaea62667fca4d423c324526aa6f0aa35df6de85a083439d9c81cbfa49fbebe22ef9280f76ff82] (by decide +kernel),
   curved gateData189.1 gateData189.2 [0xc998e4173487deb225be268d08a21dac682130be7bea8d5be0f4289f5b4f0af9c6fc87ca5752066d50c0760baa309ed59edec42d8a6d4ea71b8edd6b099da4f4914e27b95fc62a48cb8494eaea6b96f6460da5d9c46af9dc693b3b26dedbafcb21b30328e975b9ee11ecdcd9d9ffcc4d09dac6866681dd0923abe582f055e0d4a316b8025bcfa5f6af2d960acbe9e959dfafd5b1fbe,
    0x7c3026708be4c59cfdb55e1bfcd9c3ebfdbae98a84695481802fb69ee1eae387086931d551cf35d024592c15e1b054cffdc6bb70e6d6b9d4bb9bed0b99a06154a19d5cd8d6eaea2aafa91f2fa83a346e24161bba9d57576158298bc8e87f5188a5d360dcecca8b8db9d643d14e849b24d2542f91b4be6caec7712375ae5143bc9258679268b14f9bdf6dfc2ec70e7aa55f955e235e760c4df51aa5c7d39a2d42262ad8906956b00179fc8f5a0170be7cb6,
    0x19218d44046f2ac98bcddc6eb491de76af8e8b38ce47b80c11fcc17bce88c1e77e443043bfaf66c39b3e8b50752a37e54a93a6dd05bf4eeac2f572cffce72ebb298bda63c9c079bfea79e2db03127533e3dae4112accd84d9f444bfb92575726509cf7c54fcf1f153a794b3255724792f40ca786a86b2caf2e63e08f3c1dbe16457631307390d1a8a8272482bd6f1f24c4cf57b981e72f2fcb9e3eebd9c3e56f4d03b5590663d2386c553340ccc26467841698d430fbedef84e9c79252a848,
    0x25bcea9ca88eff31fa1212973d4df9f5170c1bec91966cc18607fdf0fdddf42f612cdbbbae6c654f4ca671275e84d8c88895c4c4539a138f250b5a51aa5c9fecd0e656812f5669ce22cb49856c9ee7b724771bf708d0f67ecd2772c315d5657ad21a75bffb4b0783d517239a2e7d132e14ce645ec007e209aefdfb5546820f59f8440fb14b1979742959cd44a83a313d964a3b6e267f12c8e58111811bd1f920b01ba16e2f7f38c0d0f87275c3b88348d172d1a162dbf242124035b3e9f48478aecacb4,
    0x2e8869427b88ee9811c18dd525e05a800fb4fe44d8f86b995d6912bdfced8046853b8b5281f5c513a5cca54ec4ca60b92ca0b1fcdf5296db6642e12e205f321018b5840fe1d94d9fb84930f6c62c992d717236e43845964ab1d00b7b073bd7b1ac8409f22d510def5add78b1a69925d36b2833c5725c89a5bdb8c90dd7ea270bb57777e132d96f0906d87784768df4351ee36fc8888761309ef3a7cf71b7f550d65d41bc72b68c9cfd9b76c82d6e77fab392568c3a254c1857edeece7d4618fe60828a00e5b328,
    0x1c82e18ad73333a3d6c9ff9f675cc1db392892b966519458636f7ab5bc01e6969163ef97f24e5eefa38b453f45c63c4318fe99a857dd15daf55e9ecfecc590b8f41d2587815a5b8cb1d3ed9897441f2b4d3f9a0532065ca06b18048000c999475859c89366fbde2755fb90403f51f9b1bc0cfb4b1da087505211d337a083799f9d15e5e18f643d83c1fd1d90ce4dd924bd0ae807a89f1b9cc4a8f9bb3140b5a50c068b894d052df7fda58c7ba6599a6508372091d0f3a49965020ab6e8d60b4ed5c26a053c643c86874b098507a960f8a,
    0x36a44ac14bf850e50f6474d7454521e45183f6ba8fc86da85eb494e8d80a9c3d05dadc40d36632206d6cb819883b8fbb2aec5bcbb90ddcc0d388db74dfa0c838f0e7c8e952e64017b3ce9ecaa5cef9bb6758650cc6ef50c67cf2544a36863d37fb4480d8491d3ed0837a8b15a1e9c8c74dfd9c033f6872a8444458efdad5fb78cf3b89a35044ecf7c61db809dcc29a5a06861d01e38b9661e90a833dd68eb61a8bec566bfcc7a4d7232165b2d8af40e614b792506f4f55ecd2ed6cd84352c263d08e7e74295ec5ceaf6b985a402f9bebd80524126e,
    0x16b68f1afcbd29731e2887f00c28ccc8de3789d3831e19dfee20167c939dafed350aa63586f05d25fdb407348e6d5bf7efa05c6a2949a06906af08777d8e344b5b123f2ccbcf72b9f40407bff112f62fc5c8312ba0f5797e171e6daf97e713a1f131e6b64933a8e21650289036273a2e4c3ff796f30499dc3588c60a2326c0a5876d4450ea502ad02ea786eebb4261261df05e6a79c8ca93422ee066181719d2fdbab1b9d6eb3be] (by decide +kernel),
   curved gateData190.1 gateData190.2 [0x27e3075311722dd2b35092da74e41a8da27bbcf585746f52771cbd73af99eccb1e8d3637b69ad925a3d10453b4351202b704b8fb7c81206d771be6a8323ae8a8b19a5bd346ea8c6478a21d5c9261836e0d623393ca04dd61bdc982c2c917911344bf4f11942e27f77e6888a4d9273ebcd56e8c5bd1dc4ac8c7363983c95f4f307b0bb027dfddf6962ef461f51ab96c543ddfbd8f8c5bc08634934dc6ca37cd2f1520890,
    0x187173b9cb4133297210bc70996de1ec78eac05349c936e6c1473a02f7d02dcfc458df2113d3d5397b4d5fda2ba02c2f3bc18f0fad597cb31a853732a99cc7a2cd10bd1c309174dcb2ad24fc5421ca441112d0490560d8605e83c0ea6585c2f2c94348821bdb7b94e6aacae3396ff07b355dc5cd5b6cd806f7fb52ae6903dbcc39688d9f1cd73aa087809cc2324790509242f6e8e7986864072457ca02dcd3e969f45bd37ccc6ab37a900d7df2f814aa7a70ce8ff546e87ce30dd4495f90b4,
    0x360e055a3776c0a4ba189b8f30fea1476e14a6902037c0de4df4653fc40d5d8ab46f4c884e2932b86be753a0eaa8cb253f7bda82b144a3b2190baab46b847d54c127e9e249f2cb46c782e238b5065bcb745a68dccdc55436566230861abbedb3d321e00e31c96470675f274f7ee3321abf92ddedcb6f35bbb2a4d307024d5a8aaa9fb8a04fd0160357b4c1754f4e5513812854034aa353991ceb2fbade681577103dc7d1267fde196b7c8e7a1837252eeb9007651b85909638b740aaa40b34c126c8b77755565d50,
    0x18109495a9be96dfb1e9aedabfabc806a85016841088120f8fff59ad96361fc222c65cf383363539fa9803267261c36db1f3d16f52e625ab04342ea66465b9fdcc22c665ef3d93c8587ade3ea9fa20395d5aa94f3f58c6f099aac060c519176c2ba73c3a036e7063dbb9837f7b6a9b4c0ac69d283665fee3afe71b246f64dc0f9e1818d489fbd55043e72d3725d84d604c3f3c96b7eba10c410b41dc884798d1baa943e7b94a432b5d395840c22f288071b86bc86cb1765ea1115c52310450443f38a093f52ea8614096044,
    0x1d58683c36593e6391c86f152fdcdde3d5855a4077b996a2fe7af3b404e50b6d9a93e2465de9541b8ac788e705977d2fa9010a76817b86a2b702a2571ccb785aa759e664be7cf7f727a60f64ba48591d780809702240adc0175f7daa16e419f4efa61c97846593b20633f51955970d006b9d2012d8b55a0115c02e4f41cc1b96f1cfdd634420f15393bb3cc665a5dfd85ccce9f28755ebd85335274dc363f028e959738d614e0ecf4fb079dbbdfb3c31727d7694a419d34e6ff5032eace1eb47d8fed9241ab07816bfbf3226070c7953e,
    0x188181edf085cc9c20f38e3237d4d9d6506d3afe49119d81814ecd31a46d0b44ea77df88c2529bd309c5f9e4550df2d65cd6f2242e75c60b403972a40c06129f57af2146f270b517f52349651f5e1130089e61ed0455ff28bf2e30705c57fb85c112efdb48b5a6e88f316d6a53cb19fde1a351750d4104536ad0ab9fc4417ed2f5444a715ab9891d0a1968e778ebb14e59a925bfd8134a09e829d03fe2721f06f1c4cdbb7d518335845c7f22972ff5fbcf001074409f4d81bd0a5fcdde9c5ca0d6603ae1d5118b2] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch181:TileBundle
    (Certified 90 99 (cell 12500003200576))
    (Certified 90 99 (cell 25001003200576))
    (Certified 90 99 (cell 50002003200512))
    (Certified 90 99 (cell 25000003520640)) :=
  ⟨curved gateData189.1 gateData189.2 [0x1148656bfff651b7fdbdfc65b1f47f0bc5fa37333adc95fe2d8abd02ba93d45cb8986fec67d2b47c4a7542aea12f1567efaf25dd81e15b0934362531c3f1951014d4b4bef9e5d5ff30c104e22206fddf2863524291574c4a4ab94ba25d4312f748cc67e284ec9740bdc660761ba8cf9b1a2e85a7288f76c82497775de727bd19f6e6571ddb88e970d802038f1f6d5c02303c6e86304c22798d2e2,
    0x7504291800c1e16db7c199618b67298d376adcb8af11cdbff57d7a834910211d1c67e76696a3a7898ae4c44066c12350ae13fb5822fcb36d70fbb5cb01f267ae8e9d1139c95e7e47aa53c5e8ce1206ea34c84884ac37edd375099202d2602e461f2e9799aaaeda5d44ec0d106de54336f824ec5b62133ed36c965c938f35f8dde28ae7d61c4e6c269b352617c253797463041b41a16a02c59cf2ce5d354d004c6557f3ed7db9c2006d6947597cdb077672,
    0x10682fc40903e8d8d1cc4228b7bfc365ada9789eb396ccf9d7d4c3b2aaeb563a199e3bae0d5617d4c54475a0b43a8ce63a33abdd004c2c0893d5b9df210eb518702369341c78ea98cf72d684614587787edfa7e379ea720fb5c934a2f279963d809aa764a475371c1de93a53bb1ec0aa59ff5599eee32ff23ed120823ec5d549b8939e24bc8a3886892da7fc8eafc12c7d57d4a5b33fb8acd3b1ff0cfd9d2b302f18a78c2dfeffc5ea497b4c525013505d0d0428c6fcf833af746,
    0x23e19ecaf363d78ad4ccce5079bd5ad99c83ea0204a6939420ffc2bc15ef3b4d7fddca79d2288b80fcf6393cbe334097a478652b24be32af3916d1432265882807f719ab4e68bb02cf1ed029a7c2d555bda8a3d59c3c95de2e921a35798c979476dd846f81c86799323c80057eac92aabf1152484d13a5ca4329c74633d197dfb456bc72e5b1df61c52b07664cafb1616748f30bdc7eb4d2c526d563f7ab07c256d0a7291275feb0b8ee9090de4db68c7d1809c49f780b3fc46e8ca6432bcf18a8adafe,
    0x35d65b5f471e4f3dbd253af871d7cedba10ce10365891c9f7560aee7a2f0067e8ba66bdccdee87fbe55bde18020ce8adb6472baf293268925632419c7de9e2ffb3e7e3bc4853608df980f266fb981fb5b1a531d0a1301f1e9d0dbf6a2bcbc3e9fe99ab9a42749580cc3079856bc3048a33d5a1de1dc11ac06cdbd67dcad3ced2576a21c3216cf9ae06493864c3ce882c8983b648c7c5cb2655c73b51654e7c32f146d1a3d5b690beb13dae119b4431768dade809d2239fb76ecb9fe1f1c40351a83c740ec867e726,
    0x501ce6b76f7d16e7a73a24d6b4065b33109dd9968d5feec932822cacec5ddb88288aec4ad78ba218722c34e4b702889f56e1172040ad8bc21246d7f37ae805dc351ada6e349ab53a2a18cf36ab886a285bad2064a96ac9835b9f5ad79dc7c5e707532599fc86cd35efe0c593d5c897319be43d6d6bb6357b5634105ec23db981c108e190a0186b9268967c273a065aa3aac8c1870611b65e236ca8b3c3e6838a46c76e4003faaa32f0fbe5e2deda5567d09f3166514203d20291c7b26dd653f65af7a84fc6aad0826f6d1b360,
    0x75ecb9b462d037328817979e71899730f475169d8cdb6b80524707757497be780003717a7693c96f96737407d7ec66f6e560d9f1a7e2c99db57ae096155c12354ba0e680e408d62b40ecf4315fc2175018d1449c8f5d84327ca516bbb215972e5d959e01dbde8d65d35d76f541b3bc0bd613fc6822bdcad033f6ad7eee86b850066909dfb1753dd94ab95324e98c2da07a05eb6f7d3d1fbb8730952b3f94d34e23df06acbb037398803d1944a0d6acc74ea1738c7a56d306b4b1b01376fab27a72c84a6df81cad04ffaf5ff7aa7ab40460,
    0x4bda75f08cb8fd40bbd0274ddb4b7c1613651ce91ef4ddc2124864a57740f60155e64383e7c60482c3e33768df591c2fd880fcfcf425f05635f3ac50d518b7fe4eb33f94dc82ba589c5be68b58d82211472fc1353da4c63e82b85283382fbff99e2b638c67f49a85a0c19058b551c86f8521e2ca0b5a577d51abeeba037fe9fc4a0d6fb1c9fa08b88f8666eec501dae29dd1a59599f9be368791803ce414e9de5fed3adb7cc0743ad681d8e0a9885c36] (by decide +kernel),
   curved gateData190.1 gateData190.2 [0x114f4e024584d42ca52b0309ebea548185b0050f947690a76e0fd256c8a510b15853d0e69c6ea101f64537653422af0bd80b5ab4a29055b4826a215aee2c2b57d17e015ce3c5d8a5fa0b79934ddb5cba26a574165cc7deba047afc00f26aa69e0ceb82ed20f958c22d7c126f3a61019876e4f9ebd124601cb160c6becd8c2f75520b58e501aeb6e094d4ee6f2388e37fe1a06b7cb428e084e71f4,
    0x754e369a67029e5a4e8a8f088ee198f86b28ee003e91392adf5a550b5a648672e346f9633d183d7743add6ac0cc42f94701130fe7f221e156452bc38cf3727a612fa95083ed624e4fee235563b3eac44da4db4a169ee30df19ba5a92295fe30f1af982d237403e17d037160694de27db72fb5c61d3c9206555b59ceb6747b603c7f3d748171222280ede358580334fe0cea5b5c0b0994186f56f73c04c103ba9adfff864aebfd77aea5bfc3bb44eac08ea,
    0x107acb45d4e2a3af51bd06f37f096dbcb5198ca6b927cc5a26b46bad97757f2f30896154f5c3a890848743b69a8e8a0c09ecd5963dee5e220863f45069570387147175c5d142e0089d075039fb1f9fbfba7cbc4ea63910ce12c41ba4b2f997346094bdcc032d7cfa34e10c5529e132936c2a735bc6beba65fd691c398d8b2b662aa8b0b5f35c37182bc4a1c70e714273646c49aed9b78fc5953dd42698809933f4417df50cf6413c03a5d9af8f487bc4c5fcea1180895c586d420,
    0x18d626b0218f79101eac923c90f4c14be205a55b22e7bbd86df1e40d143418e2488ba122918bd8af44971f990b3aba0c6f7cdc10dc0735abe0bfe21934c017a770b3f1a286a22ebd710b962ea92271a876263f72f7292ca3590d41a6e9acf7dd862eff59f87827abc1bf2a450fd7bd18580c8f96136ffaabe18381076822348926723a888365fd9619294f37e6e9b364967b3b357f5a08d78e1a14b2ff9a7c80e52fe2ec7b617ea141248abe504fbe22804f2c1d38ec07b9b837a6f301d466,
    0x366350d5f062b3535e297a3f854d114cd1e6115dd9e382122bffc61e9c082536a502de30ac6552ecc04e9c1006994658136d70a173b924a527267d4f1d04af135e630fcf657691c5d97930f52499cf1a9f7bc92b79afcb9e149d9dacd64cd4855ac25f2d2c279b140d968a49e59abf9248e0d09261e4ed183c4814e3cf7be502ea95fcb552becc214d582f0f773aad9946ed64a2f20fdda439664dcca738f369d7b002478cc8a2da30f362a65459376f33b9c071509a4c7f1533a437b7c0f8209416850603f4d28e,
    0x5129b0d37cff3771298614a93f13baed1109e4827ed139602cf4318c638de6001f2252902cc06ea279576d48f0dff80642bd31f78d862a8de6a94cd794e41167ceed43c582d4dee05f83e32b88f01010c47f9465ab18c40b964274a9e7c38c8e31021008ac9ea653fb44a5c3fd238d17a1a211b76b787979efc8eb2c4bcc74af8ce8c937bed6045d0bab2167d23f127ad8f936c6a0a29ddea0381c4d53d0879321f8a959653f9d44efa2f2a64031bb84b1848f2c64bce9362616547753f5746b5f6fbefbcce4479144ab58a38,
    0x88e8eb54bf6086d9f58fad883109d11d9569c8574b40ae297917986662b9ab3c4f40c11fc1d9cb4c34dfc998abe4a0a1789c1b96eab6def3f7a25205f3d7ecc77305bcd030d4fa57c8f6c337262ccb0e41bff6e59ab06df6995b5c729d8884d185cf4a20a18d6045f239aaf3df197ae9a19482a825fbed9d18041e003df94d558e71bcf3a646fe840fc5a42dc2e7ef551e1aa400c6432718ea16e0dda9bee0b6582f5ecae791554e0e3cf9a] (by decide +kernel),
   curved gateData191.1 gateData191.2 [0x11563ae0fb46756a09397b74820dffc7e264c4ee9b2778d35b75b0792717f6e962127f2d3e906e5bfbeca28915beae0abbd5add0d0acdc80d02d03d0c23fb0768227882fd6245d057cad7983c0503d1d24cc8d39d9f8718c726615771055c0d05273caf0d085b2f20fe74c5d8f67d8519a742751b2ae367d3a4e7b9929127cee16e8e58abd6fbbbc6f09985e98a2b06ef85c7a4fc53fef3ec856c,
    0x758ab70005660555bebed021804413e13b1a31edcc33ba441a164c2f34ae385b37dcc5309c53f1810bef357cab34938221177cce7ef409383cc045ecabef9217db45a1d910c6ab06e7e2520249d0a8c89a3a757643783833866428abdcbd34f0f688494d8fc1a37d93a416869686c0eae5cf77e8c41978a6dcfec8a4bfe60612de86433c5e8a6cb35eb33cf7d9e0cd01f94dbd1f63356af0d783efbf3e37c57fd0d0b53545c7a8874da9e780305b847040,
    0x108cd23acc71341666ddb2d075a8764fcf4cfcee63d1538c8b7c54659dbd5e1f5975a3370758514fb50c80b5b0368c681c07c01cdb790eb89442b3d47778b800203bb5e53acd71f60a0b57622ace68f04102632ad76e8b536ad809bce241a91146d4226d8ec0e8d5bc82f0467efae79165791880dcac75615969b2b81c90c3749bd20eb0254ae798cafd387dc5f7944010d97957a675c53134d5efc940708d6a0d73e55990a19cfb0421c8e61a07e9a15c7064051604256c5d9d4,
    0x19039f83035fbfbae593d71f6d9ab12ef5c64ea20d96213354deb07b84f99a51197b9faf0dd558094873c18e0d3a8c21938efd3234acb99c98226234e386c53198850a5dce4274db356d810613127a3a2ca5a6d760fa200b4a71a0f297cc8056d31e385609f5b0c8681dbe1ea0b78596db7be2d6573c7310943601fd5dd3bacdcfbd50c286ff9f0feb9feebcfac0b5ad1bf75414aaa2b5d6d02d3da3f524706b9ae3f5d6b945b076a63e8b2de9b48980fe959598240cae8c623a7b4aaae844,
    0x36de30e738e39b8e852387fd1783a6bcbf14035b2fb7fc69fdd9dec3cf82afca9e776ecf60b490c3e9574ea99a9d6a6b29183f7e97bc8230c365c90f2e93e0561259b0bbeb34d85dd1082db4732e0d2d067fd784f9d035ea2f35b6e3625410f246a6d95e4fd36070850bb7b3c85d580cf0d11b0535062898c1da798b7db22bca37c9e5fc07149af32e42f4bc6055406afcfc4f8439374692f6344fd38dbfe8526d1ba2ec92c4b304e9cc9af41a86fe05dad6eb62931e46a5e8a2e77e1ab2fa26eee56e064c261800,
    0xaca1551f7b887b2d7dbea6ad51a65d26e4f306fcfeb23c435c2f8fe00e29ba76c8aca97f4e90232899f66528d0096a46e4d2dbef45edddfc88a6aa18761bc02c827cf27c61c9814a45ad7bedbcaea400fbc152cfa56d7396274f9e37e8b7d821d42564f02ce72c41eaf374e5dc292b084f8f2277c0f024fd3224545065dc61596827842e75730ab000d044f2a39765d4264d8095096b4abe1c0c47de24b8f3aba4ea0f4ecb63c861bfe1e479c865dfdb3497dc9d5581f509871713f38311e902c6bd12927eaf4,
    0xe7104e03b2d88f844110a11fddeebf41cf6cf317eb6b78b93ba4880d21f56870296b93b829e2562a8aeeb8ffb360ee3286c2a133fa366f48d2cbdd7b194869f433d01347e09d1c700b05cfdc94d43832603f532fe98a077b635d62ca3c6f9d9281be9a12050b92f47cbbafc05f7ff844e3115706c82c190512788ae3f7cba0c4aba455253446ceca53e1b1b078652f90a42160a748e7362b083b2e14e9c215fe398da821a7efe21201388f6840912b96e1abe03f1ed6aa1003bc1fa0aedf0d50673c56c8d015c5f6d3d0dd0,
    0x35a155791c47eeac8f3128732850c542e6b9fd745a31095a66ac2a310278fe4c04e34d20326b8d930df48b1895a2b69c8cd97b48105c8c8226f1c945100fffee3e6468eec064807c76751bb1513b594bb9690b91ea9320ea84172f3287fc08e1b977577a4c28181570d9d16ea396a4b51912f53f19edcf9527abb4917706c9f92fce47fb01f19d2624c90c16edf08e7ad02421818b410ad820ec7fb29a75c5431b93eae439686fe0626452722d8452a572aa1b26f56580837aeafbf653e05d21fd918390e61622e2bce1af0dfd7cb1b9cdc1f25278,
    0x69b77ad43ebb54d3de425b40b195ad9100efe4965496bea6893d467fe8342bdff23872bc613d7b9bf912a207c81c799bc7d6b8f176342e18db4e3c70734ab66dc75ada876077e3a1dde94ce96c037efe3555e57facb9bab02a5367763725ce01349d0b30bcd231cee614367334077d2d16f38444a1ee75aa68388e76f0a779f456881278f4a297b83c3c96fd8c8e7e1c2f82c5e0f20f2185a72cf5f4ba5a425591436d9c1fbf3094d54a0a6a912e9f8278d8480aac35dab33a6] (by decide +kernel),
   curved gateData190.1 gateData190.2 [0x34e0d7593becef4a5090564c205bcb9e580f5fc92cb517b19fa21ad1cd843ae49912fbeade24ed24196b578b352eb8e52018385e319bc06134bf2a92e3997821a997f8f0746ba246d826fffeba85217dd0de24293e2dc073c15269af56d0d317be22d82402ac7b69d9d86c9a60404e5180a14c04fb06e62b5d983c2a03e45dec204fee48fd23c1a3e94aeb1ddfb9f66bf20914801153c6abf80fe2edd144b3844da16667ce48e8de,
    0x1663a9303303b7b274aba44bcdea6ac94982d8666a5de5aa8fb62205bb2a9b49ff39f4583689ad881e038a0a0060c0a8fc7a309d6ad55d7f51cf331fb8218f3139019909c43e99ba253cf1d2aae96687819b1839a97132aea1dff08f8b199c83489ac20e0b48fc7b963202aa09e0cd7fc3ff1e93f44a6a927c5e56077e2ddb1aff712fe9f11cfe31c6174ffdd505d69a686777df0dcad2f8d0c18b6621b5de82032dd36b3145fdc503542468e72a2d4cce7b8220ca9e29564caf858e6230e2,
    0x30e86f9c4693383bcf7d157aace63cb12bb8bed96b55e1a381bf9ec1484426dc6e914fde98e5ac98fc4b431ed11ec920067fb662b4c46a6ac151955238bd5713e1619b78b291ec6a96b6c3da3800c7ec883e989d47cf5ae47a32cf7553388b75788b7c136365155d7b29693a307bc14dfc57112558f0508885f555f9288ae791e36d444e1f6217d6e6806feec6014c90e8e7af5ddcda7d3e5c72faf56224f574d725f7b8915942befa8e528dbac1743725e9f59c4369e2d895fd3f6877111a899f0b178691b4cc26,
    0x32926c62946912332c3c557770dfcfbbd62555a56d5cef6bd837f1d649b7f8da04092474d1b28203a71aa597372fbcc29efde7211cda56cee3933ec4a1e6ab57b369a56671a44b89e6e975e52eff884dbcd0dc3ed5c71331b01e42fbcdde00f7271ca5bef7f4ae5c97d317fcbbde2943d6f8b15589276f06651e26f6bd7c1cc8f5cebae02e06a6aaebdeb62c09c6da28763528ba84aeaf4fff941c49e3091f2c4db0401576efae0a41fbccb71bd2fc01761f00fa042a50f9066387214e09eb8d4b60a0a31f989618,
    0x4be016f09467fc04fd4f875adc34e21213f4dcaef7dd1f763569486e57c1bfc45c3dd8b793170e2f9bd3c3cb28f84ace77e9dba41f1d9d31474327e791b664ede345fbd352c73c6d43fc2bf876b9138eee2d5e068798dbc9030759400bf9d94fd19b4b55f61039eeb0a43992e631291a8874c9e9422d756d64871c9bf60fe42cfcdf982e1763e2af7e737923996b822f7f6687faf9ee885acdfd6a20660175c341e14c124d1ca61c7069b6e4117fe7e1c8722314ac023c297bdc8efd8e7a0b74a5b8965fafc55d5bc8e906fe6,
    0x7121dccb95ad902812e6e220febede7ac2cc37c777c437f615e33dec2255a7db2444541be491bfe835ba8c3794e60ac9cada009edfe0fc1bd071c34fd8e9af9fad6aeac520ac2eea65aeb40fe0618de03ba285e2a8e9b26fd1477114f20ca2492c2ab35d6cef5556e33f542180e32b1b382193d243186113002e736ad7f114fac2b3850b75cef1b13ef8b41e617b3ba9e4060bc30aa32383e769f421240e70d10677103e8bdbca2d2676567287333f01ac28b6df36ee823b39154a0c5d9a9fbf351d02d18f0e24bee5a7278490b4568184,
    0xf3a648a5fcb375beecbaf53a2316d6e885efd57ce217cbfa72890c53963690dde28bb0919d683967e63b106bcdedc7b96a483ccb3db287010938eae955a29f2afe706389825bd309324de2ea71d04414f10f0422f423949e112e86098f5ded4557933797605b6c4db8283849bea85abdcd96530e47b92b227e2f0acf5452a2527287442ddd2fa81f9c7b85ba2cbaae5217b4343bf4f0efaba5ba1353e59a2bda250fe4f1ef025b160414c5d8ba94178acf1a9fa4e17eccb7baf18369c41daa8f79281c0fa84b3612b276fee73a28449b054d3be528cf180688ea,
    0x208c6ded7aba10d3bcd86615dfe6b65968855602d4698a62b0716102be9218231aff0329c7767e949ef8e9ac14b576702b12ad30d8df7d3507efd9b050cf4393cff84756fe96d9020564ff87745fb6d0f2061864ebab313c18d51a83b72cc1fceed5bfda84c5f4fe0d57f1bcdddc978100e356791c4aedf88d5f3b11648fe2d609af25ddfbda288c18aaaba38448f089c60ab7d753c2837fe1d5be20cb5a59e89842e2671a91339e96da33a2f7d24ed5fc1a80b7bf844e5ee02ad00aa5f6095859f42e60038f76ebadfd824530de6fa3e0b8dccbfaf8c38e776f3890ac846d68062d958,
    0x2f7eb548f4335503153c284ef89230b3e36fb87b928540602f7fab7f96fe48455c6bbb29674813c5b18c6a62d61bc6b2925930f9cb93f3c688ae11d8a7390bb863d673f9bf675424360f463e813e062546e244768d87c169a65f6cfd74ba8c591ba563224574e644640bd0e2543827d885c1075f7d0d38075113ae6e063d02caa0c74663e3e41d32ce362d515ba0f614c889da6c3e2a15b78ae83c6f8cfccf9be2bb3232e672c873ba2a6fa9ea3990be08a3e3b8e0fd4561914733a4e6f48f46ef4e2c4a45cfb6fda2df2dad971fe2319ac30078bb30927f3361b81c009f8054607de19384c878cc,
    0x120005338179baf8f6d7211de3b817db6158e2b91b5f2458496cce9954a4bc245cba485b503af4c92da3eb55ce8149e8062e6e53fd63354498ad3f980246bcc1c059b707ab348a1d3f0a27cfb103fde5e70b2380397a42d8b8ac41dfe0a15443e36249bde7c48def1436dbbe2b51ae8540edbee8b1af4206b29c40f980363a43c1832e820ae59df0e99c54357a53f638b81887e86571ac4c690ab4ef8accbecf8ac99d84afc6658dd04e1f86cec82e10499553927de0457a1ec6e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch182:TileBundle
    (Certified 90 99 (cell 25000003840704))
    (Certified 90 99 (cell 50002003840640))
    (Certified 90 99 (cell 100004003840512))
    (Certified 90 99 (cell 50000005120768)) :=
  ⟨curved gateData190.1 gateData190.2 [0x16dca56d6f50978a9245d0bfe16ae7b8e965bccd6acb0d74ebde6b5a150488b135f799688272887208441c9a00abdc72a4ae13bf8fb9ba75475171e750957a59133f9fc8d050934c58d7d660c126759457a7c5b7b5763fc4a0dbed1ad5182e4d0862c325551d4f8b568a12b3bc0e258d52a006fa08eb9a44aa53f6829d83635173a30693464d59b71fbbb29edca8fb59459596c78b2b3218f5300c61de4982,
    0x491bc37afc26e37d0862f23f3da6b24f339aae463e8233f99f6c2a88e4cf958b6a6a6428d26b7e8f29f64db5c6024d9a9934ef5611a6ccd3b4db22aa84cdece13856ceab2aac69d9b41aa392c47a442b505f2e185946b3fb96c34ccc99ca13491aa3e4637d1e0980e9efbd457c080b180eca5cc71a06f34310d249f19a057c61f5f43aea3aeb3da9325e9227d578ddaa58cc0037373aa06895151637728a4b2aad439cead3fcdc4b27ca2ffb6,
    0xa2a6d26189f7af8e2edb7d1b38899c880cbae6aa0cd2929649b3f7d19e3a0a120b2f27eb966824502f7e5e578457601c06c80cfe5a3ddda233dd844847b22cb31990c4347b51ac2cd92ad961361d84c3e053d882c841397ac2e4baa5cc577cfd3ab2c8f6cb2b58c923561574f2181ac3946f36a0b295f8bfbb3c5113e60ef0ac240ff8c07fa790a8410c44523f3afab5714fc20c15b1508b9b124b614976f8d31edbfedb5b2b1f533cb17a18ab5ca023e50efa5bf4e,
    0xf739cd0ccfa7595d63bcf34ae59753d26334e3e3cc9110f95fe589924353b83345381599672801e4f2d272b950bdda9b1d5d5b15379db3eea1c19754cfe2f8272684bd69295a9d61e327a493819efda0b4bdd8707b419ea4a9b62d55b0ef8f94032c741d71a066b8ba3b7495c74b8131ccc8aed4fefb0fe52c0adcbf606bd52856d8ae1cf52e45b13fa393beb73a1eaa4416da0029921230649eb4fca0f2f6c27987438ab05d00b408d4c3aad23546f66f67509501045d552006,
    0x17516395404fba5037610bf4ee991d5099cc856381586861bc24cfc1962830349eac2101165e6b9baa0c8ca4d1daa005eed445d266ec23f8c5d35e29c6a6f29e65728e68b8cd773361da8029d318c8f9c241a19dcc0928e54155aab5a6a83c75f5e970d508efae9d1b9d5176dc1c61eb039d8b8900578a11cb129dad1d4e0c5b886ed901368aefeba2a1b34958a101b71675b2208b04630b2ba4678edbf2b0484a185940529979a005daf88646a96682b3250dd5a98d760bc080d0d5068692,
    0x22f53bea1e4958b3f02298f6d50822d7a95d0a85b1e69a917750b76b72071f6747ac0adcb967136099c48b09e2a835008cc05a1333c592fdff3a7a4b5d504d09d253d94aa47c8aee6d46347d5766bee904995de510f3c4e89fbc0fc3e0630d407ca0157012bf0089ec82fbef8e6c8b984889b06210e4c8811fcf0a91b9458ec997d260c1d858b1f0db738bc716d11ec3c5a530133ea5fb9b0a51ad1e3ba3a1c3d00d13239b7cf089a2e12d4acc47f31d1e000380d658cfc7aa88239dc44317384cb829c,
    0x33ca3e4e45ee28c34f03a98f2da277da9ed583c50fff19441e735ec8759b7e95f4f38d451f02148a145561265907ac317558a3252a44c43bb453d7371875f82a3679c8fa500677a2a110f883d865cad6e85456902d0e2e063673c8af23c57c2a4a705a2be39007edb74b07f7a464dbc619288c701a4bd443e3b23fc4663c81241704218c822a04d89698044b8c06f34228d206482806bc07ac9003b9af51349098e15a0762247c7696ace3de95100d913ce7025b6ef4f38a1dbe480eb236f4974d2146520c1fb61e,
    0x4cd1341502b1dac96d99b3d33e6440530b7a1bc153de71245d192f1d8fb845eb2d2300cc81d5c3f7d547c585b24218b0815c0e7a6fb41f73dfc6e74a3cfe7de4b9795497d0e70fc541df3e5c5dc836486d04716cc6dbd54742fc702bb09ddb5d5a504bce17dde896eee71a081449ad17294298def25f444660d6bee34699f0a07227797279ca26b0828e70731e6bc31e7f6e15f8e2807764dcd1c961d9c4dec772a8ca49a5a31635d586cbbaff8d1df88557d741c87a400c2de370eb2970569d01a809a281efa6faabc57ded0,
    0x59cdfbed70b750e37371457298797563bac18aa86da005836c48c22690c7609472eb0606b05d8d55938f1235a937aed2dd116c8c72775f537c7e97ab7efbc6c48b4e8b1695bca018ab3f3330b41ad236afadaef1b9dafc0017cb5ac968bfce57af2b769a6e6d55f969f84e6993d5768dfa5b65453baf7d27d7b6cbc29129370a0b5efa09370c97c5eeeec26bd8eba8817542907e6d249aac9a13b1ebaccef2316e4327871cbec45c1a3452012] (by decide +kernel),
   curved gateData191.1 gateData191.2 [0x16ee3ceedcdd5bcef31b83782b7f7d66f9b2ba7c12479b20325dc2f69afd08e9e96be763fcca5af666ad438a505fb6e74d0e50e986f00a49a65523be6acbd356355331c84f5c32489e8c7841dd2d817493042e5492138539a6d75efa00436420439e8fadcc6635371e96759ee64f894b5deee3545c8b92cd10be3b3aebc1427422a2ca00db1bcd687270d432e34894d2cab00574e58fa8a75a282f56083378,
    0x4964fddfb114d4dac8834390d14a5ae54ca3fe4165bd2b4c25f7b95f7d68181d0cf41b3e593ee8333c3c643e41f29f5924780de498243bac59744535d403920b26686ae51cb72adaa2150582b3d19fa38c0758a6a483c1654e7af44c50813ae94d3463e381c9de521eaa5e71df49819caa30d27e9d37dce41ab9428514735fb36dce3ff1c6f46f9e70795ba15cb2d0f29377d4d5a566392bbbab37bfa97e4672459cedeafd099c65ddfd724ac,
    0xa394055de855ccbd4e573ecfb4be29b9c762af285fe44e499643113c6ecb2d4f5e829cc1a2b42cdc4ba378b21cc8358d4c531038d4b13751b14be025054cdf754a49a770d1d3ee86b7004b6a448cd239045857f475ca3743c95fea4db4d5e175575a787e8e6388df8c5ad71e20d5b0ccfb11338f715a706219bd5991015903d3028f42d7c39fefc5b5af1bc294815d6272acd35c02341a9d6bb63a5e9effd38d8edd1f48944ab5367e7b41901e4520e3ce929e7e344,
    0xf971092475da13e4f0f9474df16969f27bf7c75f844be18436cdb0cba089b9273fd871b36974f43594d2d9004111697a7c84cc20d9fee303fe6fec438d4ce0609a2222ee2e35a819f7a0b9f2a180def2b6ed5c3c8753862da2241b0fa2324fc58b4870cb6c8bf8004e3a4507c214afdbc5539b699c897e894c0314dc0ef06d1953abb9f962edaa21971b5f94635b7fcaabb54b66a5320a2e3ee9952118dc3509cc34487eca9ebc49c63842fb645ceb7ae28b13a723e92e0569d2,
    0x17a1190e55959c34d9701c77a3836221ca297501bc4f9845a6330d84d13b86807211298ab1560f3e47112f2813c241ea10942bb0ba80c5ef635908032c893dc7703dc7853345f7a877ce8287b801934935f394690c3dbd5087946e364c1f2c3716d1ad4f709bba8d13f27e6943547453174e3dee6913498f5a952ff183e2202ccd60cb00ab6ffe353daf171e4e5301b53cce1f0e1548f196f17d3077642f6b7d5ddd776d4e42e32f018200568aeddf48775aedf583043bad6f0397b23c4dda,
    0x239682c8a4e277f4c4f4d0196883c6d19712f9073cd35897622741b4b018805544cd68dc41252151970149e230b717c72532def870471a361b87cf2677df1fa3f923dc29a219e7e4d115377deeb0fe4ed335f6582ff6ae6246405cc105a4b3d1377aa28fd34eccd727468bf54aa40c3843b383d7210b0cb1231288f97912996dfc19ad935ac4472d0d88312b57ddbd53218ff2bb10fd1367450db517e0c3caca1a1d4f302fcddc6aea7aefb174cf09b030811702f2fbf8d20cab5ef6c0c36d267248c64,
    0x34ffbbdb89ccacb2ab20189ada04a2536cd163660fa23fe1ad34add2b685547aab4574a1d764e3a3b65625d28ca8c9d9a4b399b7aad2f17cb0800fd6c9870510bed0d583f3ffbab5042d69b478856c77d02d66d0b0b38bff581bd0e85cba3f76008639b09bb186dede703fc2f3796c86cac071f673b203e5baacedf638c6006f59566ae7f8dbd16580d27c2b1d8124cc2867e42e6f863fd4b8b66174002d838148e21b2580f1db5baaa304e7ffb8ae12543690f4a60bd945615a8b51493d94bbcc602c744d53382a,
    0x4eec6b3c52cca475d0f53482d8dec6337574790bd0b7b0739111ed12d031ca293fa655e84232f8268cf3eff5c4af97b3bcf81b1338b4300642dbf18c86a5cacb08cf35a27f59f12fe213defdda85023bced33ece67c007d9556725e160c4c8d169bdfdab394213394ff6e102299f1a755ad5e2077e1ed5db7bbb6286f65596bf2f53c147d320e8df30d4617981f9199af88eda60894910a1485dd5380b1d9038a59c48e4938aabf72d9216a95fa8bb68fce0871372df87e99667cd6f9a070562e57a3fc85f050a2f2ea565c2a,
    0x1de6b93be6006b780d7fc1355fce590da2d2d8033aa447acef17c4b2c91ee8f4c252fbf2aadb368dfcf979a8cd8acdabebfa238786fa6a8b5e8baaa74b33786664751006169cb22bdeccd879ece371ea9810dff403a73f8212118f8f8c73d3b9a294e8d17759da40bcede6a3f59ed3b5ab42c166ddeb25eafc30acc0c0bfcf0610fb0aad79dad79c53bf8a19ad291d4f0e81fd7eeeef55bd9cf12b1e7e314a] (by decide +kernel),
   curved gateData192.1 gateData192.2 [0x6cce5ec72f53bd4185c0402291b9584b0cd8f5ec9d85794b933910f6b30b195569101db01117abf45488761dea1b038279eeb0c866b53cba81fae011d717a07d82228c2770c8c09c8f025236498cb6b5cd2c385fcaf4eb37caf0f48f08852f3b0ed24dfd7df04f8c864283cfc9cfc4de3a5853dae409d0f2521dd57cdeec305cff0f67958292dbdfd6b0b1753afcd8050c2627a61ac9f01a1d6fbcb3546392e157274e99a51cafe7067227a29f47ae354c,
    0x1f83cefe3d34530abca8a0248c00477ea5ea3f2bffef709c15ca6eb03aa62b7ba017ce699da9a3e52074bf13ace55f27a517b4958f3f6584af5b6a639b5f29424588ac61827a108e2062d0bd43304ce1a0aecdd86041ad814b005499fec7ff1da3f808266beb0089f06727367e67fe4a05fa8cc9afcf4734d46a62e95f6ce6ae6949f2ee04f3dde6bee03471da5766d862a2ab6c5647419d511beee36c2958acbf6c64a3d8668396a70f2a8ce349313c7bde13d29d98809a08446dd92361743360ba21a,
    0x2fd4d615f23e4e5bbca4ccb9ccd5a75b266edd7480675105471bfa58963daa55915a967c21ab73cceb8b78f12e35462567c6a79d5dee63b88297c8a0e15212255b870681877405d780e00f79917211cb29ef508354b72f4eb2f103188c50eb48654b51118197811623f4b0f3e9b12c7ab06a6d2b6c4d62b1cb2bd87d88b141e5fad7403dee05315c982713803b7c976ad247f2592631e18399810644faf86ce7c152dd3685a44b348540a31af6c6aa537de1781039a223903a67910327ec915ab6e98ea621c1ef80,
    0x31ab2144445e33563728b42cff34e43be15e9ed0a6a4be24fc76b788b517203a5b4a8d952d2e6402feb4c136c6c166579758a35ad5688ffc598d5361b3aaa51ed8e95f2ba7b5cad6de119b300e6f7ec105b9b1bfcf548a0348683f5cc64774e127361383f545fe0b6abca8f623b5e8c4c41d7f7c0f12e5a3fea9fdbf448112c43f5d54360a000db37027b14adcb6cbcc444f9cdd24bc086b6159e18a77ca672b8f496d52a789f8b6b651a809389b3e6a2c3726fdd38d2aa495ba77b9e8a8cd6f1e0e373eeb168140,
    0x4b795eea03f83629c69f4eba50808696d516cd118bbd5d63009935a48fd7b9adfdd1c1243a4a159fa7dc17dcd827580836b6becdaacff309bd889ac9c880095d99d0733ccac39ab93a6d38ae69e63563723b426fe54274dcefac298c49a21520d79a7cc6eec86ba447ff670ace99e104b615af959a9b03e398f45f23c89eb934074406d10b2376a50981093e8a249139a41ac8acf5d9c5668440f071995d87caaba007690bda07989ecd5381ba689686013230b5d8cea2c1cbcb89991fdf3117b2dc89e5c93ea891e85217d9c,
    0x4df8a250ba004dd4c1586e4a5f8af3d7a56e3802fbf9adaf92377b5b34f80b15a507cab6bf91b28c875fa56897d6c86ef67000460c936ef2161e81a9c750aefa5e5663347d61e746c42cc974c3ccdb8edec2eef3845bdffaa7ad4444edd64fd30da7fab0a750e53ada0315f1b3631f650228886feb56df28a3d53f1e38926f46d4cf2a8f206e6ed833c27b76a7e76995514edfc9935ce5577e18e2214911f32977f5af857f5c022367896ea3817f0467c78cc70537f01090805ccb0936390d5fc6efa709dfc131fcee1168e84,
    0x5040068ec28d09a3995ed2b574022d038bf5f7ccd39988beacb6df63d415bc74e89e931df3d129d5d609415be183a2547fcb0d5d87f4dcbccb05e5a1aa14dde64daecc2cb10bf51afe667c95225cafb0d70edd109cd5f33038f207a274faf430b71950a1414bdc433bb20d252b34ee12441308daacefbd8b36245dfbaca2c6e26bdd311cc31fdcc9c524bcf931e62f0380bf8ad8d55663e57f6603f70355f12e8ed1343712acf34827c9b4cb8e7bff2a547ff59e20f0e5dcea4582bb7cc3b4a2c80d5e245a269d5f6beea4776,
    0x9a57b700be8a44377328529b583d7dd9e9215fd6fbdccdaf308c00a3682eb38a1c8c1c53ae7c7351caa6846f0278f1fa4f99331cd70633cb798663c489f15d33f435025b2b15f3344ef4e8cbb8e91238d9571c7164b18711f83039fa5b7175586e813d18c1815de49c3fae3be8c6c02efff7d3460890e235f111ffe457924b35ee67b97b60f47503386c60468f326a8009169fa8b3764f087f5bd7059349e30a44f94cfa1ca15b1a9c57e2e17039db2114c518e8a084953ea83786c956d664ec1a2fae69683a5f7004e6d5cbe9dd02ee,
    0x27e9db1e86df52c671a658f6864aa0d4a50899c541c31aa00bd2562ddc2e0fc610595f92a4bfceab3a702d9fc93e1b97625697e6aebce1614e9c0577d0596f8e4838229f6e527170edc0f7fcc979c8174e34607a5a9697a295759cd240cccc8bff2a9651c683495114c8bac7f18ebe11ba77e4af752d33d2cecf246cb1a30d203becf52621337907a11878114081be685f96c36e7dd728d499fcc617a9fddf0cd8f62227cc95ddb90b996bc78722693d901bd9b5dc471710f60b2e031c89966efa16bb081ae8aba8d13da23aba681fc59d0c4c9f06,
    0x15b1b00cd3b424ee800aab8d4b62aeeaa3b0dc2589b2aed60f4fadd97af5e37537ea6bac90544ac135a7191ae8761f9392efa0dcf40a5d19c26f17eaf1b06c610c2f55a9c9391fb95e1713f6c0c2fdf41812e31dc822ecaa3f7b530390d334bb5d78fe81e0447a1638d0a0b401e57c86a46dbdeef5ac04694490f2e5917fb239656607a0f6a25d0e9a151ce7d8893e082282a39880f475cb4e8c97a6e63672447224a8e6e27a6ce] (by decide +kernel),
   curved gateData191.1 gateData191.2 [0x8adb88cc7a3c0d6af62b25fae20c1ca8ab7cd119fa367c94f614e8af706b867b79d27a8a67b321acd5d1a28301edcc13364f95db94090a982749ec564055aa10636795ff90d71ebfad138404a7f714dfe2d83dbd854a8054d03a23af956977d495d9b8ea59cca3ead4a9c17736459814a548860227ed914ae82217deabfa7fff7f03f3822fa94330293177d12701b862fa1ed6334ef8412bff35d9bc10b5e92d6511d064f18506a746cb335455f79b0aa722292cc24,
    0x1be0d2882b01bca66f71620c756c383e1a9c2426e34871ed2c4b26a3f1c40367cf05b4f3bb2040f638270ccda6ad4c3a9eace721c90d3956d04ae637e69d1c6cdc071e0f3d676e387270960623e7004f8ba92d955e370c18e75a5a754e4a753ad35e26bb2b3e8da135dd423423f4038b48e7c64988aff7db803660fb37fd6dfcf8f7cc44f08c4d44f643a2809826a4c8ed7e4bdb94cb669d9025ed193a8755c13b96df66f4f41040da2529b8d95b405ff9d050b4e551b70f5cc881b873c4d78fc4746ae,
    0x2a35b6f30712956ed0105c64cf08a534ae47c9238221a2c58508a106978dc23fe26542be34d7d8a368b4aa968a812e4c17b8fb68b7c36f3edef9d3220347673cd82c5e5eed05be0deb6a0c8e9520fb5ba10eed6f4cfa66c1ae102ff2a13cd9e772483fecb58cb797757e36132bd8beffcae03a0e8f91cee0454b9fff61c49d92808aa5d40c427a33c9b2f2519b8a9a788eca4aca221903575806a0986769c16b80e0992f714e8fadbaaec31ec098550bef504b962a6cab236adcfc8d6f4578904d85f5e91926ae54,
    0x2bcb235a6bd2033f2e23880d5cb4a4c46f503ae6704ce01439151fead11e74deb11cc160951f61cd50191f58cee1185749b8db1d3b9b695693cb18e8772b13d9296e26ccfdb492a0b7b792d42425e75d75f51ebf89ad175b30e9bf804c432edd449713d2efc13cfe2e659d74e1fbaebbc8a2565ad472e1565132ee326ae3d44d7257b8ae8155dfdeffed92154adcbf97837c0e498d57a397a1fd4b720576323a78dd270e4219497881658dc7e4940e70538ed24b60b1e91dc742a6cf555c4cb317e8d0b109d72ec2,
    0x2d311dfb2023a5cc74d963de06ac61d46b89b2d2d2e3b9369f3e8bedf7ae0aa57395ea4e6d1cf7e34a54fcd9e1e87d95148a9167a6ae4d6c80f7a08f2a15002603411cbfe29f16f4369813ff1167b5e5039fa162c97f11c4e84f9b9d87f182b6b1f5111c7316199e9aef43d6767039b1828e6b4af0e18b288b8134cb69f4c84dbffcdb8100215ad2672f1720740dff8c1ca4a606770f97c8246ad06519d3f47625e5502d3eb97f057b521f6e137d6bf98a2493a34fed3a03b38cdda99e3d333e2efbc16c0f8079dc,
    0x4431fa21ffb4e3aa059ec49a0f1550a9428f1f4e24f30907c9f307bfabf5c7e87058ef326460ec32566810659fa64e562c6715b95d9022c7d92310526fc3e9bcd3d7ec8ce4e0bf1371f85eb5326189531fc301b614ea588b221e843e6d01e47566e5f1ba44f1f1b2ca8bc4f8fc3b8073909e41f2a41d23832c7ee8ccf95141d07659f67feceb1b470ff6b1b3833f4d33a242f2254090352ea6c2c99c73cec67b0a62851e85ecfaffbdbd0b5f27a879b72b3deb6bdaae1df348532753297a86414da03f008eca43c6ead89b2da,
    0x45bed0ec586f49e999180abfbc874c2b0fe2feecfdd79b929ffde35744b2353d3c7086c8fec252886dee2174542e187ab04d36e091b1b9cf7e38b5d41a0ecf5451f0f85c89360d262037c402339411e3b1fb89c5497899605586d9acc1353799b62d271586521e99e9854c571cab09594558ae189f157202128910bd884f6f3fad33b997106d5d957cb4c668c699bdc64b5fdb49a930a192689d1215605352b2715b6d1114aba32334144fde8fceac9c6e9a65b7e20df58382eea4632a1c1f713351cc5d25b482d652f9e77a0,
    0x686ea0c3da4ad441292fffcd50a921786efccc47a12e15bc187f51d4d15856e2c7469582d1379e9da57ebf343d883370ecd25c4b2f6317d1e9c1a6cc78b3f43f066934a0336859e881631f29b8db9bd6cab5fef875c74a7507bdbe5110ea57aeccf6ed416858779ea7e7dbbb33f4db61f744c8292165f29c6ed07b27385538d326820c2ebd7c010533d7b595e253fb79a5c5843ef669e87aeecc2050f0c76c7e916611974255502b7b67e62d98f5f8c23fb6091b8166219bbe2dccbdbca52593a52894987950f3d5b91a90cd9a30cf42b2,
    0x9b243c4cb4ea7657f97b9f54e30a84d986c8118f8460fed56f936ffd015814918230147c95649be34cf40b4fa832e0403554c3e2fe0e153329963ce4b6cc9575a8c1c770a169bd107331bd805ec4e2aa3fda0944801950e7c48598bd3a9c94be1fe4c03aa5c1db888352d350ee8fa931e50d8fd2003912b0e2729a8db3b144660e9f711cb5f2c9a556ac50ec931a1120b42cf5a27b9c772e812476fdd6ba203083b1af96a9da9fe065b3fe198f250448ebc42d32c56ef19bd5ebedbdb07f88f23a61f7146f4772127ca0813dec8a9c529571a1aeda0,
    0x9db4353b4b5b8cb37ce1ccac5c3d67103319df9757f6641f0899a84c5c4a721bc87261342655f0c66ee48b9a050bfa668801bc802e37aba7e89ed24814fc3074c6e54fc239b03a993fe37c10ff8a2a6204eaee472bd67b1d3d983111363f1274d8858d6b8d2e8b0c5c3f0379239ae45818bccdd2db86ce05d47f08d77ee07ad9c3bab4a5f1fde8de9347fc87cab56da1ae4ea15adf72a4930f9330782b4ac03e3e6796dd71f833d5463c1ae1568118108cafcbc8c35ace0e211843ba686fbaaafea757a6e127b12850db782547c6bdaa097fdddcc76,
    0xe83d5f37f4fc44cd0d225dda88b7e38a7471b1eef9384130a1d1093b93300f29409c12e3931e7125e179246221c6d36b2a8d65a66099f59e1fb7e16733a9dda35f6bd48f48fefeee0a17084ed5121711bb29c3f4b8610fdd05b9b7ca65328b5037d386149085be1331dfbecfeec1c7be465e6f37ab1c76b13cc2ecfe3091183604d1193159eae55fad815864273f85721a377715c3849ad49579b2be5796c08a15aa7d8b29839d141020f00ea9dcf05dc2e5869c48c93b17f58f61fc4ba5bbc028126a7377daefc425acc54d50906ec7c0417de3b0c8d90887e8,
    0x2d43e203ec081fa9cee535ee96a7913fb43340e8e6339bbbb1eb8312f645e3d9f609f38ae3ad9007f3914a4dcdc5071333ee08749c19af102c4563855d4cc22aa171f51d5e62f72d8aaa3359aabdcbd2641a58bc92dfafa0cd0d1a142deed91478ffb96592963d911072432ffe0619e45fc44f1429bd08b997016863f3b3619a6a6297fca5dc0c57f894df147a9d11baaaac3f52db086f6a30aff19f3b7caaaa109e1e0f4213f5261927adf91f4b99649f4f1a58f5a68a3f0a5fe9570524016349a6891124a55d4d8f47fa681c795b7bce5fa1ab6e82e47bcee7f9b67e61f78c120d623c5b22f0d2,
    0x29f73170163ade39c35b36576feeac5c567beb50b27687e6c00c649f8ba6bdc8b368fbef3a8dfbb34cc5f763260a7c9517101b9506a16d8b8270c68c3231754f32d5ec36e72f5760f2f82bb9756d7a2aa9b4ca966fd2030960b2b5d9dc239515912c5c58ba60f32bf877e6a2fbb2a0b709496e78bf33d47515c1a35fed092f76643f27137d37228372615e349cc8522eec2a7930b82ea5c17af604751156b4ed49d386e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch183:TileBundle
    (Certified 90 99 (cell 100004005120768))
    (Certified 90 99 (cell 100000010241024))
    (Certified 90 99 (cell 100000020482048))
    (Certified 90 99 (cell 155008001280000)) :=
  ⟨curved gateData192.1 gateData192.2 [0x1d74df6069423cd344965e94b7dd0666f1b57c3e168416c58faf1f1907a09c0f761cd71d13ab8bc1db8ef425c691004aed80f9e1eb63e4c7a981d96373d2bdab4ea1fe408d3b226bdb99b578377d4f5492d9e2451d69ef357e61f9ca8af37b36800f491765bee2d66d485f4ed0c0d367ab58a50c9317a155525e9c12653835bb8d3ba06e6dad2cb88ad1726ded9311110bacbc420e6e51f4a7783953bfbeb65af9dd03a,
    0x4064920db943513837136da40bdb2d688a8a134fede540ca904f7b55b25d2163fd4692563049442e53345448ad1d292ffc0b39275e5586a707b2e8ed8fcb2f4dc1f03418aa87ede544e44177f844b29857d06a2d14962259e8b64de93d3cb3561443e117b6efe2893d708d762e077884c192adad9d5b67df5f841fbc2a276ab291698d7c09570e149cb29c0ca26b9bd02c66b80b1fd4fa81812b951811f3463c9b7fd8a84b6e68e3c2a90972c,
    0x622362d83c428e034aaa68e8c88d769b264fb28556d699a6a5543cf76418ac044641ad6bb96c956429ced76366169e292a4e4a9b4c85661bcfa988bab83e0400c6b565ba3773bb57f04fe2de30f61d6e6ddd3c30f4194c3367d04d68aa4c273dd63fdf2793cd72f4fe03f6e468675de0a484087ba90231b2bfe3fa407bb830582a4c82f4d563e7143c4e6e00bb2348e3838cbaea153f2ca1babc973527f0ff4e27a46c242a82d03eb231f7a3216798015e,
    0x959fc04a911bf1cb78af624fe55d8c50370e39f60059a320c8dec02d1aa51f54d97bc7e29d83a8a6c28ee80bcd798f2905e91af9cb89af997a83ca1a7e3e56a28577e356ce71ae1ac3beb801ce152ad404c5fae45a5beab859b846a44cd74d53f589679d94f7be16b751c6d83970dd9855232feefb5c2ef862a49c896085da701c32b818be6ae9145d7db81c33e8b49b583fc9b034a0328c6ba16304cda336b897a17e16341f7eaefe32366a21e77e8a4f2439e3b3c,
    0x9bb3719822bf489f5c9d908ebe18ed31f0e4feed74c5b26ba4db8524fd370eb0bf22ff4e4349d3f6d02ae53b41ebe2cbb514c99c223e82e955c44c85a6a62d4963dc56460239c85f7795a6aad672b6340ab5f8799e6ae4acb541d48b8f38d92a14d2b4abb347c3a3d49d6d56724b48bb4162f2148aa171a2f2cbea3b1136d67adf10d4b1068323a9f0fe4f3243846108da640cd9fb734f504f792c7ee238c387f1ca9923649820f237b3a833fafbc97a688c7c888ea,
    0xee3162c1ce915a96c980fae87262e45454ce8018f6ce5ee9a5a3629e9af0631ae875f7f4212c904a90d54768deab16bbc2853cb20440ee2bff903584c40a9369e7b7e467bf850d48956473456925e790c246b61d4ec4d26ae807d6610e504f1bb73a1b0d09bba8666d1c62e12d684bb3cfa6105be6c971bbe1083a60ea6f7caf6affb8d7834e18d48fc5ea2a66219fa6bb403cfee0cccf91a64cb2c744dd1d7c13fb48869a0a8310986b5a89c92bb14940b8e4959f55de32e57a,
    0x1699fcbf27de4785f8e5d9f098bd51e7b717017761ab7db62d8ca8a19d4041eb19d131897c3589afc9120dbbe525af1b9f3a7d6b19296df061111027a597ba821625d97093850ae6ba5d7da8429afe5ad29fdc9395a6e6c45240f3146b5a84f95c066d402aa6ec914482cc98ba2784dbf33c21eebbd2beacba25975c77e40860096af51f692781389c44b2cf6ab1e6471b6ad6e7f0270fa5b35f7642dbedbce6ac593c7f640dddde4d1649e4f82fe49f7f7b57acc12f1f8e3c4785a221b7c6,
    0x17eafcc970e9faee9786faf2e9448cba7f86087be78b44dcc0f7fdaa465d487c6390349d082204fb02ae512675c34381e2c877c757af0bd97cb1e05ad61155db5c00bb90c4400cfac1d679f2415a87ef1f1ecc3cc0c3876a8cbaf88b49655541a89bf6af2db9681ec5d22097f54d8bea23d2578bb5fd96963fa402743274ff83b1827829f732c68a35b0f82b3bca1ea726000cd736b885ee95e06a443f1437b40c53ff0b2ab161cf4a757f5c9cc0aef52d903948ed84f56e36854581a849b4,
    0x13ca5fbdab5bd2f5bd1f08cfd111a8aaeb71775f64fa12af9856d6e43166c203be8d7310c501e6bd50316fb18aac8c4e0fcf891a8197319676e8fee8526080d23277b1635439855a100b4ecbaf3103cffa598f1658458bce54293826b1fd69f33a030a73ed4fda4635ed006b020d548a34b761cf7c4cea3121120eaca61512d4286ed551fd64e53bbcc441c4efbf4c600f3a53dd41268230a68be] (by decide +kernel),
   curved gateData192.1 gateData192.2 [0x177e7e02c996013e4008bd3425ded817611b8cb7c9a09c4e539937bbbd116007290ad50c6a6b638a154337d304cc21458d6013b67e97929e13f8a5148c945b337717060dfe011de524d19585beb808cf1646822d08fb640302b1c888bafa6904bc6f8d600e30e6c484bce91f6849efc55b0ed825f5a4435abb60eec9c5820e2074ec7eb4e849f621285959e52f356b8a1a4076c04718be63b9cd6a0b8e583efb937acb5bdf06529c0d000affaddb2bdfcb6201583625c68e6bf9325cbef27b86e52d1d4,
    0x23ceedf75961af7411534926508124b26a0c64a1694fdba3cc43bb06df1dd94b2d6a3bdade565d0c8b393969b0eb73d8a4dab03c2be77f63e3a5138799aee8f2b3a21981dd81879b3698373387bec825ae04148b3fe979997677a5692438430b730e4d2189c604a409511f9305d2ec3e6811a8eca15e16515ea7b0a03d83361eabefb1997ac1ef341fc62a7f2dd7fee0bd56d67ced4659176cf5a60b71c33acf221942688ae589d08dd6c996f76d4a42a5080e85d5c8da64bbbe1ebb386c2a64cba178a12465e43e,
    0x25b4e06b644985645d242b45d93624d36956cf3b4e3ea28be606771d4e93003de4271e7ddafbddae608c9dc1f7a5599ff5e168ee5755d02fd0963b80455bb6a18ec04cb14b8c59e01d8dfbe9c4fd50f6085c62d54faf4af3c46137a810270d39586360a2d037496583b39ad8cd3c26a5ef3560117a8e296a08ac55a18bc8a808317c7532d6324e84d1a359564d9e6d02bc2cb91c70ed1769a890e9d75318ed4d2c9599ca5e2cd7ed9fbbbb941f7f76ba047ffe1f456738b531d9a7e53913bfe7001e121cbf68bcba,
    0x3889d833ead7ac9fc2fd9bb6c1f2a4b079a3c7cd9919ada7dc1bc3e3dc82908361453d658140ccccb8fce2d9dbaaa895c3eeacfc166581ee1066014c843855adf2c1f1682eb99028f93d46be53fc7138b78875c9404486df1d63fdca66b47bc33daf35c2deaf43470f0fd93dba3562d89d8eb3552fa50e240ba1df393367577d196304bd7b8ad6e971a7baf8cadf3a39860ab5e7d5811e8b1c4504c3001039cb81d255ec637d26e8b4c71e8b9bc7ce1fe2e990d3b0447143878a8e28e5e32cdbea0d7a35b52be8c0f31a6c5ae,
    0x291cd91721acb8aceec696e42e7912e2fc5fd902a91550a9a213af07405816be176db4bec68cfdbc5a204714911e417a63308846ce1c92c498036fbfb7c7a0804b09fb24d429da6832ac6ec146b8fa6f52da976afefe964a8a2b4446551e0987982ef58fb11ae2e2ed23c348b332e67885f7a6270849d8d97a8657365e8b7b29a3c5812002d472d2c252f3302e1b39e894b85040b0cea03ff2716b05d49cade248b2fe96ee85c5e2614f8804a7f985126c3969c3d942a77368b160507efa27962cb13ee3a2d7fbac,
    0x2a4e7d45f288298375dcfa6dbb425051c24419daa45ba749d75d52d7e4d1eebd42f86eb42a407d3dae596cdfeab9255956384b5a01b7864cba71a548744e8213aeacea4746673fc4c0fe83e53c379f4bc69088d37edde309c8715de043d3904c800ee9329cddd4509d9983cc4f36d2ab58248ba4ef595f498c0149839e4f93e6b65fcbe7a6877ddc1235b8c75931f82c03119a4a330273595749182c2253c0a4cf3b27e6520d733cc18bf0e5d5c97e1194a1da670d05fa5e9eb5b97168acb89265705d5aa03aa244,
    0x1ef8908ae2284586edb20689bffaaa7f9fe4d6d85ebc7d4e146f55a41f1ad760584aa49476e3bd2aa1aca371896400e049a73b07df683890aed6b91bdaa989e1247e8a39d144d57c62713a868695a96cb2bc1d3263c4a1d474849ddc1909d02676fbd2dec19b0fc899a6e8ef4d738beaaffc0e107fb107a94aae398953fdcb682e3c2908d976a493e9620d7e5d9545a09ef14382f2fbf8040ea0cfd89940661efafca8aa693c1e5163f21214d3f4d1f1467053c7f6f5c41e9237077b20b3980ba230ab4,
    0x2075c295e08aa717850996396637b9550c8118ed39e8efe3f5d7e463cedaab741c3c1edfdb815621048e741a83df28573e9eb3ae20d3a0d2a52e367dfd73e91c2c8376ea6e0c28f97d496a113dd34b2720870edc0c7cdf8417ca2e7c44f3579c9119c0130883a04aab1fdb48460270b26b8c0c89737044b188d45b82349060e23bc012d7b2c64939884dc38731f447e3b390eec11b8608798362dd519e924a354d23ddd4a4a557b96bfe46418454093358ed12a3f751be29fc7d214c3c41295c9068fb2,
    0x8cb58f84ca505ef7a662e88f7696970435a3620552312f8743dc867ebcaa8a8c3a4b6103a2f2ead73bee477451646c409ea0a1bfb78ec44425961966b0049827448d96bfbfbc01975b8b83592261fa39b9e5341c3f2e49a30fa6a0f59d9dcfd0961b5140d60bb1709d97b371b2819ad5a01b65b70f273968c207955e85171efe240b9874f8fba3853d5d793471fd6d991a] (by decide +kernel),
   curved gateData192.1 gateData192.2 [0x574a1afdc288960cd9088fcd62ab364ad60c61359ff0bad38b017512ecc566eaf9b24662b1cde7965faefd572e7c540cc01fc3848b6925cd5844cf408df3c8cd3069d923d30a5f604c494029ffcf71861abb3f7140a0a959ab8c02e8a008d761f7eed8cc2de6c402b490a3c727dc8197b5326ed296d1bfd874c15f66c38a3c7c4110069a2d644b94a597d512adcd9493fe,
    0xd175d6c6dceefd5fcead11d91cf49cc2ba8bb1177fb26ffe16558e3812bb6ae0e168de5f03922d4da5ef17aad58dc9496d64714a0f388990e9eb853d17774a4d604e75094219a7382aeb5e431ebe4b9551a86184de2] (by decide +kernel),
   curved gateData193.1 gateData193.2 [0x796ef9f862a7ead2be907654d703d62d0cfddbd4bd2b801b71876ca3a612656a707edb1c59b280433278dee5bc3b84eaf749185803f8dd5906f075f65427e8f93da7dd6b3da93ac845b65ab4a29a22a9a976bc4c0497f089afac9d0625fd282422dc72a35e0ce037e92d84068cce31a1e6ff,
    0x2f5c5aeaed59961c769b1b19ff8ad72470e5a766a7f26a7d95c10ffc4e7059305b1bf8c69045992e024a81b1f26574f51625fa2bc1362eb1f0ef1509c813c565cd1b91f4fbdb6bcd73d1540a9807ea701e54d41c15e674a182a19f65fcd35a24328da0980a9b512e8d0b8f4cadc313f266] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch184:TileBundle
    (Certified 90 99 (cell 155008002560256))
    (Certified 90 99 (cell 210012402560000))
    (Certified 90 99 (cell 210008005120512))
    (Certified 90 99 (cell 320016802560000)) :=
  ⟨curved gateData193.1 gateData193.2 [0xd7f88ff19e584000d1d0fe917ba67591fc1bb6b9ed41bf625cb89e3cbaa2433a9c5bc17b99deb262dfe9f817515ae0b5b1f106fd0cd140d0833a3c0c69fd0c8aaea9d1a1fab88c610517740443c238e058f2a7af980d3ecc830c9232ba54846ee6e3e45629606916323aafaf207cef318398fcb602de4335c199ad7501fadfe252f78b0e8cae1ec9d6118d507736cc6a6b4cbbc132a,
    0x2ca5f22e86120d5a6cb6bb02aabb9ec41ed7aecee1e839b438cf533eb2b0ea880cae10fba26fd50ff44c4964c6c6af1f0ffbb6b38d05d2aac8dba0b7d1c6167c001e1c349df45b9163198c78ea6f3a472ad0a7c2d5b01cad96a4b917df3cf78f4242b16307dd99931f50d892347fb8697b415b2222e3d00f01d16bf796346e0615139ee2c8952faa6cb0ddfd0a29f5892f52731c6de866a934b71af4b229e4ba0fe07784ad290f6ccb50fb738e22ab20,
    0x19a5082fd1ba7c2682f8485070992158e6e9cf0b7712f01d273dec8f8f1e2db4de3898111e4a4852d56fb059bf8884bacd1b614a8bd88464d878ff72eccbdd81228fe1221b82a5715c712fdf3d1100ab210513ace361d5e0c44445e71f88993f6bb1d90f1b430a5bdea4e37c68096993a392f6494002cd5ee70684b8a2db8f97b75a0e3f5008c4f164bdaa19d7d06ac296b92a11523d737634ce9fc127ae1b5a86139ebccd1b18aa53210ba3f365717f1035,
    0xc599913c20a2ef3a9c0652fda3497987fad55cf2ac38a038edd6639a194372db6677e0bcdc5a95559e383b84b8c85a1916ee3a3e106b17537c0593fcd950d58db02fc5846d9c0689a81e813f04a7f3afe05a3f9ed705694e7639bc3452d0cd65baa7659a9182f3a867e1112e64986426773e35b9b1bb8a301c07145245fb8c154ee482de54e76620578014c6ca88fbc5a9f02b2081bd76d8418adb381a60b9bc51a8b2c00e0dd9086a557f4476607d336] (by decide +kernel),
   curved gateData194.1 gateData194.2 [0xd9884a221038c8100418a05120e17fe9ec2c1b60d4ca81e02a3ec8b5631b6c13c9377277ca7d1ba3c0aee59d45e7a2b0d1960f1b503ea331c2118aa4f388eea20f113260a86670026c35b7d62abc0c9e1109bbe9fc10969f24bb4560388f75b60851a0291dd191a0e62060268e66f0f20cce5181b05b24d8cd4aa1f4b266a42a568d1e600949b729926ea18edde76b8f051fb96757c,
    0x41f493bfbcc68f3a75bf6d5313abc2a0df86be0057f4ae6a751ffa63858fef8b5dc7943488bd63bef6928cadd4a6da9e9a4473ac8e801c2585b2629b7b74362d83ec5345c6cc0b54792b9ae6267e5cd59ef851d3efc5aa5a88963a4b08a958f7560093b172f420bd1b8b562b01f08df42d3554925c90693d00953409fa1be288c6620b42e4ebd2f33dd647cb5c798c5c90a08e46a9ad929ec3ae19909bfbab7d91e9e211f569f200d,
    0xe2ffaa2517f4458762c0274b5809a731dd99593ff0f3961cac869164ac716ed30fbd67d33c10e5c80401b49fab67caf4aea9d647fd8736af768fa1c9e2dc3beaa0791b71be75f16c38a5bec5a46ab3d9de9e28b7dc7dc13e0bf98ae8db4aa9ea40f3a2dc793566a3626896c5925c6cd304040cc338811398a3901568d45074f2dee8e4cc0811ca0eb7b41441df43991a64f7f6fb8cec85f89435e6b722a9edc27dc6a333,
    0x1ea2915ecfdd19505ce856d61190bf6f6ccd783aabbc2b7c801053eef3c0fa0249d47df84ce5889452e602e1cb7e63a9b5e8817e3233630fd5a3ed2fe85d94b4e9cfa46c5b63f7646cd4cfbd62897e698a1540f52172b72c9a34de2a72170e932fdcdc42258f13c22f1b4ed6c2d2d27662] (by decide +kernel),
   curved gateData194.1 gateData194.2 [0x12a793af0ab20b3d8834d49dc911b8a85e549439df2e2a18aadd862118868dab2796b0fb5cfbb5ae87ce0f20fc72448779e5a0c60b163b78863968632c6903c23026fa210b155b334a228a34be672661f5c3edd9c2657ee0742743d0ce0b5991881910f66f21be160b02b90e14bbf884e394499b7d3383eb746ec6d73ef3e286b640fb3d6c0524f5f7412aebc053e3f031b76041302209167f1433ccc4ce47c0b805c341264b0648bb1ab4b11b72c4f7cf99df8c205f09943a281cdf6ccb74,
    0x289171856f2d44c8d0a71376626df1aeb081592632576bcd2603303dee684453ec56301b16fe594341cbee4c300fdf7ce1bd4b58bed1d3ef6c562c646d5d98fe130beefb3e2375bb482f97a2057a7d5929593ac232410063bf1462356de378878940cbe0a231e8f928dde5b19c263d2e77de7ffbb710d51eefb35dd53dacfb9c7478229c3cd5982804bde51f09a16bae1165307264b8cbc50eb7b342ca1f6d435693863698025fe3d167506afd76b9a9db203fd518027fd207c9f11acfe2297e7d1d1b62014f3f84,
    0x3d27823b330a77797644f28dfd410afd0bd3a5d7cbbdce4c93f86742da8681ce47bdc261e8fef6b3818830e9b694f6c5e5ef33c1561b60ab5df376d65029fe711ff1ba13de564d6be74235d108f85e0817f9804901cda7b191f772ccbe6e295f84776b7d627d67d56e28881f09d859d60e9936292628b2f73285af6d5b3ebbe433d3fd1dbd89a7b1a588cd9423198f653b1ef3891ecb364e9df3c493c0618f05931f320a98cbbbe837b759e16381096e35a45cdfd901aa3f390e74ab96c3385ab6bfb87070397d9a1bece4f8c,
    0x2bc561b6374da961b3926515c8e4332d1c734b4be7a88cd90b1747df0afa2722b19de2d360ad67be5eeb80953b078424ae34a846b378f498ca8dcfa8d7f4f92ad7d79fb93ec197f709481382e42fdb61d70f78cf4ed8eb44b05231121ba93bcf27bbcfd0421715b7031d51f9ecbb13b6a09645c83ab3822a2ce1c668b2fbf6fcb8772ea512720870dbc6944bcc82f2518e97483681fb7cf4f3af4f68622357f0ca973a52389a08f0f73c6d34aed1259d24210903f448c00ae0c46e761ecff20b753447515d4481de,
    0x2dbb92f461d8bdcce6596d48cde7989d1262640c95fa0fcf61f108bff53693824acc7f3e1fd68d4110cfa14fdcb8110c58291c64a65d685f7355937bb2457cba4f39423dede753154407eb9b3b8a1ee336d743c6c4a4ca36300be231395995f7c9d511f40f545307087345b495ceb52d59deaa2f8b3fb9689bb06eb2e1e6a92ab3bab9800f859c79ca6a1dff5dbe377ee088099e4bf844261799a1f80a4ead32c8a02ccf13cf59448661656a245e66c492c8b4346c88515cb54351c4b71a5a9b8234a323ecfb66c2,
    0x2fcbaee49842f61ef0621d49bff8b72d52fa67a60fe6d87901fe3e3dfe58528a5f31a63904bd7267111701d662f937d49f046352a4ed2967c74f4d581298071525560bca45506d9afd8887824de4a0cb5f178a703356bf832fe66a3ae4a121055246abe58821150ea679c8f9d8eacda92ba0271515e1949f429222c6a67f3dc1e2cba2ee6508a24b403cd4a127ee68bacb9daec475956fedeafbf80e63db7230beeae36b3b00fca9ec7d8724dace738ae33abc14fcb760eae10f84676d30f7da7758b16ad029f860,
    0x3267efd2b24430695ce7b8c74a1f66ad7895454fbd9bc36f9488ed8a63e5d9712ac2d42d2bfe7557a67d1a2e0774863f4d17d36b244f48e0b6d4c28d03cee0f63ea86485d758852d728cfa624dc6e0ebbd63bad33f9b1dca05bf5ef5f009788b471d4b3c8125ad6a810dce9f41010380e2817fa7990b1e819cfd017ef70915915d0eb2e9fa7cb3812dddbd96d86e26818be13418049b4c73dbc2de4e94135166909964bd04096c6d51c663475a58c01fe029aa99f9bdde17d4ac276fe09e387fd4108126b22707b2,
    0x3543ec5063f6f40b8b31e669dc5b384c73fc0412653af44fe71ed7f443b92dc81b7ef6a55778d211cb6d0c1c0d80a34ebb964f0b571b8eb4d2fbbba4bddce3255c95a19cfa4cddaaa4affd25a935c166771c2aa0299ee0fee214318e6ecc95d8936999c31f5512cf1c1b6b3ca10c371dfab9db96e2cd4326e9bfdbbeabd0a1ee83986960da6769378c4bc88d0420018a518c71dd39dbd26382d7d92bb8d629b1996dea86db280bf569855896349812d07ca91545757a55b1d8b0694fd946f172af658893e703be62,
    0x42eed975f0d469a3da52a003468227915e3a8b9ba7538c3da7da69f92ef58c7429c604c6cf54fa3365fffa715ec4433728bfb1e828d7e9df09f56aa190fc833e7fa4d83b198925ca5f3f3380c9b2206ddb3e42764dd9ce48894afc3353ed39935844af8d9ec092fe00c1d35ee250c0af0cd41db36e6507287ff2bd873d87e55b710d111a23125b55962c053db8a9133674f4d22c3853e5620bee38ae6d3c5784603af028fd61846a3efddea6014843631c130a7178775fab8afa264e8a7ec5da5647111eb5c20e,
    0x10432e8a05e5f983cca7dabbb5a792f4818f232049d236a268bec13e4c9e9434aba92101c13f463fec7f8676b55ce1005f2b2ebfc8e1c31358ea0d67c0b1194e62bd2276158c6a4113437b349bf131c3fed2bfbaa142e8eea22803803e156f062e874e82e59851a46e1597f458cf6b939b7b4d5cf82834cac3e773be4558545deb8da35ead76e54bb1385c3dd419616172514e87f8a14fca7e0b9c78c2a36] (by decide +kernel),
   curved gateData195.1 gateData195.2 [0xdd44fcc55a41db3aed834c3f470bc72a359ed78dfce86dbc09278e0d1d7d7ef90ec2e25483212dde0ae8164ff6f23cdde0608b28377a93f30b08ba335ef79a10786f67b5006fec0559c7dd2014aa4481ebd6dcb2e7529480152496c21462f24909c3443d6b417502d68597d5ef910d95e3b79e47b5dc84dce3c639b142b1811b060decf8714d40efc15b95708305b9ea043685db964,
    0x246974059e009876567af9595d736df30c80804d8dc0613e045f356a0b05c913b29ac1ebfd4691274bfd1ea88f10c1da459c61aae4b57b7fb77e111e703baad70483d45c065a4fd562a7c430320eece28bd434bd260bfc7ac45aa206c6a2bf6580f7b5949b1e2438131415a4fdb5851269f4604200464e5ec702f5485cf7e753db11d86798d1751a6cfbde52fef5ee4713df7063731599b2c6fd523238bbe4c8f20568de189eea35b632dd7624830d706,
    0x18465872460fcc9fa1ecb1561840caf2bfbe292a2fe0843bed780ed0820090c519a5b0a8e65a26ea8d57d721eef7da3f7fcc9470fedb4946bace1e8554086c66dcf6463a5acf4a51d28f425cf8317e98bfb8cc2c0dd0e89771a2530882ca66916c6a678ff1f67cd9d4070a7e3293141b1c7325ce0dabaf7272ea10e3f1f318929b6ff5878622ff0070c754f647f7db4fcbb51ae64c79d3114c035d136e49cccf4bee76c0465c9c6f27,
    0x1151f62f48f9d936283af51ca2d56bfc454df5ab2d506e2c85c0d40b4dcc2691520b3d7b4287db435ec5a13cc76ead51f029a6b8aa5039c6e934bf547b0c66a5128cfa83ade850d9b8b513fc4258bfff1a8ef60d2434aefed7b267c65f1494e0215836eac51a5fe2] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch185:TileBundle
    (Certified 90 99 (cell 320016805120512))
    (Certified 90 99 (cell 210008010241024))
    (Certified 90 99 (cell 320016810241024))
    (Certified 90 99 (cell 320008020482048)) :=
  ⟨curved gateData195.1 gateData195.2 [0x281a53a8c1cfb603dc9375dc12dadcc68d34e03a3159c1a849bc22341ad2f3e120f5120b80c41d3b922d988038c1cd8f4148a5f8338b7139374a8cdf1ddbb661d251660b445e535edb5cb05f392adf43d656eb5de8173ad4899db54a58a80f2ed5060694dabb5334067c07ac17c9f7b7d52aae98ec91333462559683a1c7299e9563ed9188a5f9133422a932812b8cd4f244081b40d467cc4cb38b71551ec0e9d94756fc18adebd87f324278bbbca76bdf9505b4e8f812839d5f7a1684c499a8e1665c7c4cc177de,
    0x576f92d503bd7e4ad9611c4de7eb8828678cd873034e849c9e84aedc25274e5190c7a360d034d598dfcf1b73687d8c2ee8869e6dc66f4ed49deea18aed798fd41c715ceb3c1e7aaefddd5bb101ab80afa24503194059c7c9242f8bcf4cbfce6bcf7dbacf8af762c914b3c47765bfe50e4093eba9505b7b3903ae186edcf4a58a3704b65f8e38c5cd09250fff5fa794436d09beabe1a5886ba5d7e9a3502699ddace6211f4489346266d2598028ef4bc4dab65a80235efa1902130c031d4aa320496943b3a267ce075b3b43a25f757ea084,
    0x3dca1285ad2e3d21941296bbee3ab47b94a62eb9f382f769d9555b981317cc0828f0971303f7371808444febb74ef2e427a38c5bf69c0b3b6143343b0deea663b4111c3f0428b4ddaa9c1d2ffc1ab81eea929e920f03b9347375e216f45396b9f93c8d73cd64bdcdd7955cc47581e2861ed9f97a9b59bf7d7cce12021c0a2bcd3875eb8dccf637e38d9db63fa6661e8de92e38160e454c94db5e5d9026e8cdd4494029251c93afb8da63187545270788acaabaf74f80f90df635df94fc21e629b34f8cbcd969ce306dae942f0,
    0x3ffa59c8c4ab7f6a1362dd646bbadc93d17a38a78793854734069768189e75ae893c8d911ef74373b0f59a69a404bce0a776d788687a72d6b146a5fc07a2c56c2f786f0271796fa023aa465687c5855c8332a70dc124b8ad1a04bec875b5f5f905a2c5011a58f7ad6157e3fdc8a10c8dba877bd563a33d8668fdd4295f304cf8bb075693130e8f79eec8f25dda5e87a448dc7089f0f0de0491b52164211205188e76f640e098c39188b306559b622365f694bea6b3c84842cc4c6fa7236f16ae9915b185ec817ce3eda190230,
    0x2dde28337dd8647f3d6acb6073b466127ac2dc058d9446cf045c4500589fd22b982927859033d72728dcdf971f9515ffdc6017045f47b4271608b26d52432d688f95df49869fe88dab77230683eecaaf59bbdddffbdd20f408e5358ea635883b57bd1c7d687793a6f9686d82266ec8efadf2e0dadae8b856b2c056a4cbb5c1ec1bd0aa771559c45c3be9086b7d80bb4b802e8b817644febafbf4a1aad81017bf1f900e7f488e0461bd4fd634e866da4a8865cef9a17f8916911c660ff789da568e89619b212fa5ca,
    0x30cd900b1c84a69fcd97b8008ed08fc6d9645e539dde619f2364f2e469890bcc1d4db9481aa36968438b213b57568f8d1765f81c154bfc12805ae0fd48b3f6ed5a703a412c23cb015d6dcfafd06324e64b3ec4ccd8b7824691413e2d7c556736dc21626fb94a44a16995295d82c4da445cca23880e4836cf0257970b6c3a26fa2379bf4a2e8ce1effb697bb4cda4f955443793ef64ecc4494a0c1692caea74ee30d42563cbf5424266a4f0b06005060981f0a81961bd15d413a7ac0e589e02cf233786a0f9d674c0,
    0x24875158777f98bb24f3dfa9a4b6e710686b9b9e605e91948b81038d21ab1d86a5584481767e4bf19266a4dde9fd748f6d2df16503ca241a9c0e80d74322627f3e9ad72b5b1c4ee7808671ce4f4311dd75dd7ad70b60429426606462542229ba81cd0295387a174ea829c9124dde504457bca5e88722a8deee0993d0b8f797e854f87e65bec8a49c17718dbec9e98facbdba5363d9e1a3ad87d34ecfd8895e8be7988a59f2c57d9419b80532e0516b9d8cf94c16fe456f9cc5c5c4a8cab2c543d1e3e62,
    0x1e82f091156a51d9b14ad57baed4f61ac703754d7aec531edde602d65dac8f6bcb2cfa6c47f3383bc00d1e2f529c6ffabcef90d9c70a4b2f4f3b498618f3333edae3eaf5f591b3ff0396fd6e8ee0f8bcd18769d60148051d34e07bab2202f7aad6b6660fce1e825f74c15f9896c720d37d09304cb4f466467d00d66ca7185c63a0f7e4b919a9cfdae1adb061b480e8be74865b1ec0e302ef06bb48c4fa40b67ad8718cd8165ffe5553b1e051a673fe39f5dfea0b09b71,
    0x29962588ab356af228e9c24eca8d2aadf464007904a9ea42e9b3e82883e44c42feda3166408e2e98ff92ff18c1f9e10208a2055e455611204eae4d7062f32b6d86cdfd9afbb906dfadcfb55c81b429cc9b73667525386040f49e] (by decide +kernel),
   curved gateData194.1 gateData194.2 [0x23124ed704f10130605994fcc9a055a14ad0ae095b0dd30970193a29717e98a2bec9b8a225bae68648dcb96742e749b4d57e47b05fbe2c7c088d1002cff7e7b64b819feeeec9d4cb50e9b80897778ab0de1dff3cbb9d24be48541cc51b68c8ba088c35886d1b4a9736e2912a21ad8cdb27881843892a766403b72bfbb5b85a57236cb1e1cd66ca4a16bc737ed9c20ef42794cc76fb7a5d14b7e6e13bafd6268824f8b28cd2519953d44ef415287c10d901f4f7970eb564d8433ab3bcfb53974b3dbbdd245f851e8e,
    0x34a6f82ffdf0b1962c69103af84b9b0a55ea7276de1db3501b142491382e993145139344ec2740e542da17a9e18a7dd4f143a2631d498a2e46bacde096c2770c56c6e4e87ba3ee8c2e7131f4e7d1803eb3e49ae1e450c40d6b5b62b521ff0ee61dde1258ab3489c4ed959df6b80e4e87141a5a67c6d3ef07e94060daa7324ed29f51b6ec01bc66797e2a3da596bdd1fbb091fa59e64fd5c533abc9b7836f07f764e1396aa26354e897b1918418dcd90d1386025f37fc84cf543b7e27f9a98263a54035cc7683c272afb32bdcc,
    0x377795e662d62a23c02b516538b1575a66c9e427dc7f58e1a33247e86c8403f0666462b4395d51a869b355a4153d6e1b7d12cac65e3a0b6f28836e15cb824e0680f9845272b04015e69f033cead2d2ea5b4c7a872f29f993cc0fee923c124e4228fa1cd22ce2367ba50766bc5f662428c648d3a2fc1337b4232ec37ef062018bc5d95f96ce51000ec4219ecdc5bb74b1f9ef98eb854be537975a54f26fc7e7a33a7b1df93c5f9a30d978e25af511f3ddbb3bf6d64beb2a95f83e6c67423ac5c30ad200519841afcaaf7a50644,
    0x3919e162c553cf14745c33a62e61616e5123a263795700523a1e9408a9d41b310bcd8a8f65e1e664f29374c201ac2574340a2c64bba1e514c3c7ea757e15732cc656d3c82bc8cd152fc0dfe6ae91966fbe72d100ee66e83c524abf7df7dbc023f887fd56a79b08a3f466e097fb7a6f1e8bb18fe4c93eb78b30330a570c64b238789631df851d551fa4f989f940d67609f484089934e39bfe8fcef63fc9ba3b5f1620255d90e2e0b01d85f8d2fcaf267601e3ea09bc98b776067a9120ea958f5f389736a3937a28d32487970c2,
    0x29e7596d8b7b4f82bc82be3c9077cf82219b3ec209583c44e7f1cd7b4bd1f91c0e12165b054a0776fec3accf742c78b6e08e37007a05c48de6114292ff0df009efc908f84f22e52cfb84e9c9cd505f21f5bd694a55026ae4943683cebb3619182aab8583c12cce1c668acb947c3a686c5e2677d0936e646e3b07f02ebd0dddfb86d0b90b56d35abcbd8eb265ab42b7d9d3bd8d85d4baabeeba2489d9373c0890f355c08774864085dd8898bf98a04eb9c9565439b2689bd889e08eb989e7e2c0bbf8435f3dbd2dc6,
    0xe48a2c1b5b38e9e515382ff7d1c712041a298b85a00c4dd8274ccb31d325685c97d3ad26166e53dfc5eeee3998724f4f9295584a5b67fd285c9e8ee7a96fc58ae0f55deb624d900feb124b9d8c9ae71fd6d70377e98f9d9766aa6332b39177ff36bd3446ca472780c435c4a116dbad033924cdf0b8df36d38521af5baa983af14c68e0dda10deab410f2dda9a6c215f6eb4369877f695c487500128822148fdb946b2d4ef15fe52eba7d21b5b284292a81a46c889a69790a1bbe,
    0xf8ccaab44071ccf251b288fffeec4281b662d09fe5adf63b2cee6c7f7b88296c1682a45ec65100506df318a0218cd29a6d40155b8b0131d37de28eced316f00209816a141c754edbdc64de32796217da1562c224c2661580db6df7cf75e93ff5e4b2ceeb235e6e038d38fd76a590b357a2936e3bf0ffc43f9048b1957d69da1670d50bdce8af859f0392c4d3c9c9dd41ed37793da22e21674dcd4cdd2eadf88d12207d68e3074e3b09805a472c9be2fa64e79229e58825c9a676,
    0x74d1c99b098d009fff562369c70c4832cea8ae2901e1c35bed5b4bcfdffc922b969617ab106beb36ce815d52bcc7417ae57b9eedea90a10f168e31890d05ead38a300cdd5ba887486ee49d96ffbc2fec6c3e63a5dde9df070a349ce510d715bf8706446337116aff2633dac46] (by decide +kernel),
   curved gateData195.1 gateData195.2 [0xec9755b19e1faeac6a604736dca5b7efc75be4291c85abd951ca455fdcff69acd0bdbd957838a67b8f7e65ab0c52ca1f21f3def46a21e3f51f37b1cea641ba4d66037eade0bdd0c54bf41434d62ff2146353eb04b255d6e0bf63ae52c07375fb64d847c101b3de54d97c7f9d4aa69d6d03f7d4be6aef476856fe77f287103e50790fe181218ca26656858c42f8404bce940f16f3f09cbb7bbb69489edb0f9049a452ed1564e8bf760bc24f3aa1b554d23fcd0ad5898b67bd2e3b27e05fe60f11bd2c08ab77aec309788f0f6092939246950f8cbf54af3b079f62fb2458c22,
    0x8f92fe91f697d4b5ca711d4f4e58750de4a10484fe505059275c38b203ba310e4d31dd089d70e88d41d289866c8eba9032b4f0854188efec33269c036d665d5e94d87715b6bf644d4991e2fb40a9e0efc1fc460628d5b2962addd98fe86109e1c473b4b9900d263db2a85aa5c9685422199f6ca7fb83dcd0436d2641fd90e3b0053390227c6ffba8bb424478308b78ae9f2096d855f1cde1d25750ce3901067d0cb748fa9c6d400cc436f034643c2f1ef2229a1c512831fc5382b9c0e6f0e9e9c731ce99f728407ef9d70ffd9b8d0085d6db57f7ddb4a16407d5309944b48f48bd623bd233016fe271eff80f6df48c7c3cf247e79ad4109b1562,
    0xf98d141cb8444711a6d221244e2a4dd888b3f70f7aeef48d55174aeaa0dd6d69034f1977f56ce717c1d703f722cf2f759668a94a3c4f87a3e7171cd2356d08bcc1324b26d5429adb35354cbc64bd2c93c975ce80928da44aa6f49a56bff88b810a5440b4f7c2a1bb8aabde1fcf751bf3c1e4dbefc907d784ad045d2d553aa515bd6b89d6b36660be36e57496513efddf8038d5ab9cf276f2bfcc2bae731ee915a5e9f29af65228169b66baaecde2c1c6399fb9a92d1814e18234ce3f192d2082010623e25e3968a50914a715fbac9f346929aa6aca6667b4e675aaa6b4f08,
    0x7882460893099f01140ed474bf2e46e42791ef26682e18aad08aff4a1983d36ddc32aeb5d63bf0a30f8a48615d782fe4c19c7e0216363bc9cb16e3fdeb288e4b2448193bba62cf86576b51f9ac1f82990c52d7c8d8df2b6400bbe9459f980427425167cb4ae101c80715851a912f815814048bc9a0dd040742b1a5e49c37bee4c68781fadaec9c3fad9ae558bfc678c42724b843c7df9cc0e7823d93aa65c717b9e9a5546f47f391e2ccbc626513513dcfd02eac1a03347acfae13846072141a708475dab2ac396f55ae7592def8b573282cb34d2b2,
    0x3b08cf11738b4fc4a6bee4a517913868385265fd3e7a2922970e3ab76a79d3f46b212ce0323428e8fad3716dbf5c2a7e27f7d4e83bab18ffb31ec80e82e8905beb7c04ee801a907e89c5943ded0c8020dd86ee95c6db3951343e7d77fbbf090952ae712740740767ee9aa9b5d4ef9c21484cf166438443b27ea6fe5853b054cbc2a1186266054008bdeb105b2ae79fdd8794125de3cdaa14361772355df163c83b5708ca30fe7b9994af6d47164c2ffc61d65969f7cad4dc3db2c48746e46ba19a9b5b284f62dd3530e9e3590,
    0x2a70daa213c7c45f5695a17ef135b57f199009017dd6f4e019b8874b0b70599d9735dad4cb3f5c34a65159228ad3acecf70888fdc50bce9645768189e740a3c8e2eee38e17d12f114b26df466f0b6504b007d10946202d842730432674cef060acd64dcafeeb4be2dc1647dec1cb538242eef2b5f7c6d9a3450fd4c34bd91dce8188740b95a3560284328be83c75e54ff37cfb78bbccf56bd0ce563c7ed3d068a147a7f966b4a0e200e0f9af5d472b1a2aae876e1a83fe577e65f7c6e6dc3bb55255f29e5f42217c,
    0x15bfa12c217acd6841ce623da3116cae489d07f3c0182a79491ca45de5bef7b65d874f9d3aaf92d5030f23abf4e8c2fc6f60971bf610586b9b6ed311e2ec9e17bc7dcd6cb62a4b5aec3480e42a5e862a8886fb2b6786dcb8c022077c00700a44909750a571a0aa7b523e28369a1c7519dd84d194b1786a6513d2b06c4a91713b77942e372ffaca6f782973df5c8279553f376b12360f760ee559d7cdcffbfb8d13c7ecd8b9ae85723c436a56b882aa5cb5fd6ecdd2885b36665f6c5d498b6a,
    0xb56e5ac247b82390c88f614961efdd0fa11935859627ec340539627bfbed35374f857e6cff6e605863ab8487e9f661fc4273afe03525118dbba4ab8bcb00a4e82ab2b2502a577f483613af09dba85dcb4c74e618bb0722fb8733500a634084e7bd619632691aed5f123d552eda071aec8388009576c3d5aadcf3271f75a6f39b79c6d5c8224cf536dcaad7e16dea9475981a7d9be21b949f97d5bb6caa730bb707b8e3a5fa2783d6592e09c6df7bf4a5dfb1ef0d66c,
    0x3dd44f5a9273f3fb23db0607517de88f9281e4cf5e73f29a2f69e3495140b9c496d5d25b41ac7ac10be77492be74be990a41d98de781344608778d74b5d643e0f9bfe8962515247554a51e94c1f7469e203070de9e] (by decide +kernel),
   curved gateData195.1 gateData195.2 [0x10d0d930a52fa6b03874da63aef1497ecf5272b8272317ee36fa58df3ab91fa2417a3ab70d0379f721e8054fc4026ab3e28023c599d5fc2fc5d2eaff8a0f64de895377bdf0e73e63e6cddd2ce0ac76bbff8925d5307959a25e487b3c71839c54fa0a9781b81dcf4d71e45a310e5e2a1cac76bbbc77d36a2d3985d6480510716568defabe56a765c24ec85f7994b06536b99d30b64ebd806b80444da65e70e2,
    0x91b3c188b15f9fd8788cb9db60c3518ff74a388b65fec03c44386b0d59ac0f54a2264d75feff3429aeb82785c31b5dc7a1dfed4d89757dd47b5f3ede38e24f4339098531a1a1ee4e8ea3313ecc012253ac325e6c4c6c78f4a9ff455e48dafb71de28b9b7b018346310747d2daac49d0c1bfd3841e1ff361bd7e38b24112a2c87e9eee535066dc3b861fb00d1698517da448c8fc378e,
    0x57e70cb781f50a48745f0a4f95518898bec29fea027918dc9506369c3891c33cec9f6f3aea3ceb2bfb13fc464ff065482580918788358dc369645170277535008f2f8071797701ce] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch186:TileBundle
    (Certified 90 99 (cell 500025602560000))
    (Certified 90 99 (cell 410025605120512))
    (Certified 90 99 (cell 500032803840512))
    (Certified 90 99 (cell 455032805120768)) :=
  ⟨curved gateData196.1 gateData196.2 [0x2b4361ca0c07b5bc26a8e1ed1724ac8eddfd1bfeb9121a4e15a8fc4de18b89ad7b92a49c2a57a9d9e95bebe75016f132f3988573e8edf7e4c850b932da4d66f1fb6f0150e02a982099b3dec8a93b2de37e7bea19396762352d4473c214fb94abaa08f4ca40025ab1d059d0a27eda6c36b573e17561d272f4984e44d8085bb391354d49c8b1058b1aaad78ffe0883ec8222b80846925363c23d31aafc835530bcde8de5c,
    0x1a0f9cb19f97672bdd31b5041a827873a724f43fafa3dd47fa6b8598622ac70abaaeef265894c40a4d46176f268332a381551d0d6f1918be088f539c9bf86425415065b9193051dc30d5a91097be917e2b2b914e427c0f3fcda8e9de33f8b4372ed8f41d4886475553cae861ec1f72ccda34aade64c066072fab028c9faad4a2b087b4768b0fc2c83bc02e2618db6d3594f8e7841a3111466aac5115da50260d2cd09864e1ccc56e5bdbe3bd7f4250fc8,
    0x8a03bf8f0829cce02d1a688ab2a0a5d46642d4c03540a0e17f0742ac6b483d062d472a6265cb3886f4e34a2e6b9b641cfa2d2209f60b22777f71b6c3b78890db6a1c70985fad406d5d825ed9b28e332d399d3e678bed84d86e1ef8bb34fa00756bc9870027a30d7028740286bcc2c7cf82c70cfaecfedaa0a4a0c9097a99b6904179e5f27bae6e710252a7bff288e5514fb6478904234cdd4ac8f5,
    0x1aecb98180cb2b5fff6cdcec33104e6c8d511a570e9e4ebf95db3a28122bfc1b3741f575d10e6504e8fca086781e8f80f04207d45c389c3299c50e5d38ed8e46e32037e] (by decide +kernel),
   curved gateData197.1 gateData197.2 [0x10bbec35f78f48fb8af9ed4e05d402c1b0e3c0cf1961fc6f161962c733c7b91c7668bcc546163916e4b72e684d45e76cb2231fe0660796bb8520369f0583bafbc18070b9926326fc0e0f1b5e64069913ed440794efe7b967e22af5281a56f4b77b369a84568ba6e8606802ac5b071020ae7ff7c6cab5aec189bf6bff0dab5e7a73a90c5ea684495cdc42e3ec8fe6693928282a980470c0e20de07c0e13f854e00550e21c0bb238564dd792b5e08a13db4d720623df31e21c311318978f444aa55bbbd43f47d4e643d60cfabce7c10b9021c7b4580b84ae8d55438c1d97f16c,
    0x18a156942fa998ef451fba09d8083bbb36be52e8332b5af4b5ef23c7a1df55d4cae6f685365e644b473d2bf1d41a1089f9d49d47fad5bf37e598dabc6c6a9e214bb535b0f1cb2253467cbdfaaa2fe260d035fe9422d9d2848b2cf4b5728c08fc86341d9b41c251fad39885762f0426295567a2fa69a1797d3839502a04598fe57b7e3ac355caab2456df809c1d3d34221fba59737275bea987bb4125cc0b237c085d7602dccbd1551e4bf58ddbe229d1e4ffd17d1e899450d6173c8547d339e017b5ed79b56fd41c42f999ffa93bb2498f91d1521f53c62b422f564ea208245c28484d8,
    0x18e9b9df4beb3f466acbbdfa9f835dfc50ef83b3ec5ce5667fb825f3e61d9e6410a0938751b8c61bef130c663bf88fc9247ae30725cc71bac3dcce2c6497e462362ab18b9f500c71945aae620d15e78f9c405741be4c4ae7075ecee5164cd489e37e9a7653c3fc91c22627df49ac3b5405045ddd40578afb935b44dd2f61b2ed8685f7a392146227d951cc2952e103c4f0a107fceaf7c239892ba8fe303b5dfc52226e2cbdab7f1986b38108fa4e15692c032b64ab147322ea0f7b6d61fbaece7c0e05d71a5d37ac675864c672a8bd472de07e084c09e441c83b1455b36d23cbc224ae2,
    0x24f0fd28adcc44007f7bec0464c219063d53d0020c54f90e506e59a09f9aad5955d774f67fa66601e2d78407e67a4e0092872c2bde4d0f5842cf9b366a670df4e2b02643b5a0b62deabb8d0a560cc389feb06b7c5121497bc5c5c58d61d5882d129a5c5c98899b190e96ea818341c159938168fbd0bad0d1ae9f7225da770baab3a8b85887199dc8d9b77134299ae0a42526093801afbdf469db615c19ce8ba9b9e71c7f4664e22d035fbfcdf45f391b655ad0461b3af3626781bab85955e09dc1aba0a92b7046242632247603b55be5b2ef484af1f3c345e2675a3084bd8e80508cd3b95d895f02,
    0xc2c95a68efca933c72acf8b3c2ef2137e8933ff9684f7804fb0b6c60d8183290c0ccf30542f33f2fd79f0de76f7956f02002cfdfbad394374b73f243ec877abc1f73e8eebf8752f5b01774a2650ffcc415035624f35fbffc7c4643e821f7aa0f78306b74b04f80afe3528b46ff25c7b0a2780d3b3b25a4d58fbbc49043093f1777194b61c240bd3ee9acd19676307b643f131ead935a9a26f1f5fada165162d64f7c86a159d6031dbb1524e4ac3ee7af8e68744d52bffc012b044fcbd5291adbe34916a615b8f46360e3c01029adcd3a2d688b11317a99cb9c36,
    0x5defe88cabdb6e2d8e6a994babc8f317f9b82d7eb1a623cb8af068ec8b39a88b18337effabafa2e24502fe4d6e35adf0a42f0f6affcf52c1c88c02655f973ea0b6d820832986aa3babdc9615a37ad03c216e9012de0bd745d5113cc0868170bbed20a3e1bb89b4788298a2b8bf76f5f2592540e71d42a243c37417224d21de6976010ba7cab9d24baf10c469ee6bea3644a493c0e7cf52c214859b13a338622ec007b0f949e7618bed38f4021d5a943b342dbed5f2e61a92f19fde0490154d77b6eef7ade02b4528231e27635af3266ada,
    0x42c35c853f4158cc2bf93db30d1e2a5b971bfa55f34e23889203670763fcabf0ab1d5427c3cf806bda2a261396d200c7bbb88fa3486e803bf11eb5b9b199865e38f397b80a54d6209344c94636e51a09a00435cd037b99c9b987aafa6af3091808a269caefd629e99658d9bf2bdc44872f8516bcaa386edd3dd4a5636301e2e7f72770c88c5808c3cfbc906c66a9de779ba797b453b236ac052e5eb58766730513473bfbe7740e5179d621bb6c7924517783008816a296570e0e582a6f5e32eae026aac6c1fc98b27dc97ed74,
    0x2ff9b3333d9ec03812237d489fbe302239d0f7437b82f1c662b0501861ec0084aebda38a2ab465b28f271cf0a11066a4773ea713d9aa993d30c3df7c5c9eb7f30d189c481d75b775c0390f98e9c09cb0b660875f6ed68002b9067dbbd4bbccf63431c13528780629464abd8fcc69b248442052f8695b9cf00da60831acc3f186d8700838ae3839494e13f92e16edbecf2fc3f2d92549b0a92414f8822c584b1ec7c71848bdfeeb22be375c891eb93ffd1d6ef6ccb7bf75f5c2cd37445b8b6cff2bf98c5f344a3356,
    0x18deb23f5b3726ab581417b79be99530eb5269c09634273b5fe549ec14c500b82b350fffc230fdba47d496bd2aa3f06cbfd1093b836ad59f6f2e8a94a3e4312b685dbb4da704a228b71cb3a5baedd1b07632023d6e62f11faabb9b41661e48888d6424435f56c04faf92d0489945ebd1f81d84ddaba389f8892a64d9e5029a252a8cad26e04e3d8e918f263d6021169901f23037d5384b35dd068138613b88dd691f939a7ab8d7866d08838e8b8ffe60a1e5437d73d92130a5d215813d4528,
    0xeb48d275098576f7369294fad78f610cdbc1f2704f2a4603d7ec87edb4c5b95376fc555d55fc94a3e53dcb133943f82a92cdc67feab315aa481b505e0f3fdb4b0acea3cab8007018d40ba8e9bf7ba8c7f2eb06ffad23c5633e6d732b22661cb411492102c2eaa1546a940deac098f7915b12d42b06] (by decide +kernel),
   curved gateData196.1 gateData196.2 [0xa0602c18b804d7061d3037f28a3d2d2f5d5a62fed51a525ce4062b900b92ac97ac0574bd09827b900dfe9e492f940de114c75177ea70a9e0a243d5275c561172bbf767cbc5593e396694583fdc8cda46388199ada88ca42f5699f22174f6e9acab5e69c9046fa176c344468a9efeda12d11567a0ae7268d4b206c4a9a3d59a54c0411880e757ca6756419c2a9e7dd78b42d340aa38ef2065c19d481cc550b3841db3d84ddc44b431fcc0f62563d657811fccebde902,
    0xf0010036b2927e6b61773ace8d887ec6d0fb67b7fe58212df15962d34f79d888f509ca35467b072d2d9e80856c85858777e5ebf275b4a25cc8f3623d86b101074e358c3907013b7e4eaf99036779f448a9687be17db6edb31e0841dd1443242448b508f8e0c37fa7549c98fbb6353ee48d7ee9aaac96150761ef951e02fd0c98f0565942f017c5c274c72492ac0719111cb8bbe880ed7b898da3f030861a606cb24d84d5e0c8d0f6c8047a41f0df357213e5bfa128fda38fba70,
    0xac7608d9ccbc92257ccd528fa21214ff00e74ea0e6f828a81ce9cde7759bbf2e2fb3b77d503381ce80c691cd05b30d934f339a74faceb155f9c22c0a6517ae2477f7d3791688c2d8b6a697ebd072f4cb8b725fa9db591d4bef7a407502d1c5f883c88b8fa4d6a5d4bba9ea70a14d960f623c3c13e44ef2d50e9617193962f8da6b35719ff4969f2459602e2e2a7f1eca7697f80a4696e42244017f34b491a0a11e8baa58ed2551438ed2e58b5e7cb2ffb6276d6b30e,
    0x20576e96b789d5205621722fd56c714768263f3586d65b666c5474a7d62f86b7eef601176df519eda0fc38588310a8abdd7d27f83cc94593161aef4c77765252b8bccfd2c9a9c13c295d3421507cb0b7379c8ac53f207a8d2c1f1caab3cdbfee664eac5eec4fecada0643ed27a37415c18bd04a8af5d0174ed61381eb850f19617ca6cb3a7bd270e7ade040bf9fecf621f34cc499ee27ce4a5e3074938f2c52b61b60212f96e559d4cf3fa22e8b800854069f,
    0x1eeadbd38360afb01356e625946d105817bf87cc6e6fe2df70106e4706e8a30839feb86b38f6794c670ca9c48d38ded2bc413c10731c5c1f36b5e882248b70d4c61931f74788aabcd1eb27fefe2b58f7afafd47c5f51f421cc4e09eb164b10dca88264b3344f55993b9e37b2b0d776468d7c272fc87a5ff965d37258f8db6] (by decide +kernel),
   curved gateData198.1 gateData198.2 [0x11486ac9d5bc9ee43a0ebadc1e98d73a29adc29fc5e30e9836b48a7e3a688b058da8aef62dee66fb6aa38b36c81cdacdff2eebda4e8855bfe84101dfc09c4f3f73d04c55b9c0e30d90f5818fd890fa466391f9a5e454db064e212bd6b7cafdb61599dc5e1a3ebb5eeca68e4076e5f2ab280eb0bf1054ecbf6689decce29954a938274450ce327b4f964f9884577a2c69b21d767c76626326d863558e6be3555a9339b83fa7ae05ecc40f3e9878396724f111ef27ead6d4a4fa775712a1a6c0ff8bb296f01dc1047704b58b0df962b6fd094bf8ddae211517a193f1da067760,
    0x5af3c503f7719cfa4e12c47238e81ff79217f1ff6bd2a384bedacf4ef47f2cde172b7b2e9a243e7efe51f4cc42caf5d85d0835fad300aca94e1ed07857044f77f06f0ef8ce6340c02c8bcc0bb6bf3812993007c2f3652c4bc9450d88db1dc5abfcd85505109135eadeb99622d8bb564a59f8e39405f2d732138df327bee6579bf1d7731356443f753b82e3f2234de4740037ab59656906e3887ad746438d6c517d5dd1f72cee81d97c6f9f02f58bb28c8f86d5aedc314c8d558b4ab4a3997da6834e9a59fb5ac44f868b8e71e6352de7d4,
    0x5e215d12b866ab6329bd5239dce3d42f5cc5b3b90c964e2def807708902fa960095f37ce495f2dee139f05a09f2ca783efdccf3d95062210247508f31a7ee00eedc2cb2c02bcca986cef3893e5ac107da23ab1db67a77b1a052c4dd61daa674fd331ec445afb389555ede72cb5a038de9a8d808e99757aab37adec543e120b54005cdfe2533957e2a1a6f764bfb63ff825816043ff4526d03629e201d8a4d286f9ca5be47d2e8081bb1146a406a36248ee922749dc955d795f287137342d08430750a97ee8590a3b41a0d053110625f754,
    0x2e18a4a9aa6cb9141125c7572d1fa1512b9e38b4aff8a709231acec71e44ca955c99c7cefbcee49e446be88a77339f5dfa918abd596eaf9cea49d2d25881a01ab8d9e19eb4ecc34d05719079ab5eaefdf3a43ab1de70d655a18618b91cd2b444079739265d823fc45160a731d72106d1dfef852da3db33eda7572328dee9b568e202d42bff9ac2b4da4cac44858f98930cf61601a0e0fcfee036f0e3e719195aa56fb38a274a59bd962de345387b151b21f86c95140d2a8134ac2aa9536c7d20cf02d4cf18e94364,
    0x2ccbcd13b3a5dce25bbdc146fdfcc57265417ed0145a905bdd155aaa6f53d1fb385be9adfb952fee4a00f30251530b2c082990d63b0ae729ef39da8a5318e8970150704150853a289141d7f8fd0b25bf35ff1e7144b528fae35fe67d401f9e036aa1c91189ff9be39b69beca5b70261f29d05d08e62271bc5549f689797c31bdf991eea87005cc7a8d3335abb8698ab6e92a102eac794c2146e551bcd0f590418ad3eb690272babc097396c3b047fddbb8fc885f2aa769,
    0x1e4df6825a04bba99ebf0c14463de11cac8db5eda795fd840bc456902bcef3cc5694dac41fa30cc52bf0e7d3d7aa9067ee243c949e2a5b42abf0176afba813f66b877878f9fc72a6ced61deb1dae8febad2e37ebb675bf03b49e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch187:TileBundle
    (Certified 90 99 (cell 500036405120768))
    (Certified 90 99 (cell 680040002560000))
    (Certified 90 99 (cell 590040003840512))
    (Certified 90 99 (cell 545040005120768)) :=
  ⟨curved gateData196.1 gateData196.2 [0x1c7810d0c8cedd7fd40401979da57c824f2f6e0a2a5a7a9391c75f1a8f90fd7cf979f38c2c938f0c908e0341d8b7388c1c0ec35f100866def9c2f6e6b30cb281c33b4f33fad4976f9e8a3b401f13ce97ace71a30d516f38aec3816b690f6829234a23e035eaba88eebb9ec5e936b7ed1110a418fbb05d4fd088336a33895983a40dd7e2e3992f5e60d2fbad053382c870b0681187399f6b77a81922b2a13dccc4675c3335615a5697aae55cc8708afc26161a275a1c0827929539ce9b0180af14d9c162,
    0x13d1d0caaaf0d4ba83e63dd560056df6965ce3cda61c74b44dd89f5b1576e16ccfc6ae22328e010dd8148a8290274be76b9ec829b23e5b6e1844a0014893f9b7351eb8f76deb3bc7c4fed24c148a5649687e7bd0026b49a027c3708a8f699e7a0e2497102e3fb22559fdfeb694fe6e525da46ee93efbcb8651911dbd2b518b0b44a47c35d4261653b747c53905fb85cd7030f08eaee1e5778a4929e9fea8f96a3a6e3246e54376128f4a1d1418973cd76997fbd294f544ca8733b7fffdc6b2,
    0x1437efdaeebf1b927eb6534c0121b79fb1909e36bd4c83b422a5cb2f007a3297f8676b158967168ef37e895fb1abe5270def5098fd10883ce1cf5ee6dfb31d6dcd7979d15301318d15f0b60ea523ee0d7cb23ca0bbd3eb6416b49bf4d8bd597af1c10697bd6af0379861d7950b0a62e766cb6e3f5c568725f80d0e10cf04781361900f606b0cdb35d82d815ba935bf9af22bee01b315079cf5d00629a9e49c28aa7919192ae12dd5488093e6ba6f00ce9f32cbb4ca709b78230f8569648c6c,
    0xe6228f636a947ef9c46d72663d3a5ad39cff5561f0ba84dad025c4101f35163642cf907f9fc4a4c407ee1088153dde6c5efc90e0cdd2f4834938854844b980723739de43f306047abae87b26dbb476cf89728cf59c4111655b7be71fe7b4bfe047367662be523af21a0e11024d777c6f33589f905587dab6c83f693ca8cf1da5eeddd385d255f01515ca691355150f2e7e1988f350f5e10af3107ecc23bd56a520850ea03ef8cb62172380d4c7c93db5201c818ffb6dfed16a38,
    0x7481dfd97df572b15720c00403c92f051de164fb510a002346005d03af3b5578ce69d24df22844f46f0ca1cd645ab5f82aa1a6f9264dcdbafc50a15b487d6018eb503785f4b038ee89a6217eda59bcd2b055a79a9ede1289518ea44d3e707dff303104acdd13cca3f8514c1e159d3b261ef4e31f3a482d0ab2ef3e3370907f58aa1ad77b439ceb5b7c8f1aa4ba6cae626e34146b4779dc03606b1697055ca7e5f0f7453f113aaf96c8cd9a9373e42b8aa2,
    0x10747be6196ef7810545e4b829d460bb5524c32fafc29ebd3f0b005955a6ad4852f0478de2762b423efdf89a343cb5eae614f99bdad78afa725f739027daa405f007e02838577ed04b0af41a15885a77f4a3858f57ed04ca1027007c7a1c51169374978e9f6eee1db65e845cf9475a558015927e79030724ae283184c4408a717e7c23e7adb1163e25f735ea] (by decide +kernel),
   curved gateData199.1 gateData199.2 [0xab0247062899588f3265526d18fe4b4892e4d8422bc2cec092fd91790e3f5d6e0d2108e4f27636184c58b0a31480cf80e10028ad7c87fb5d6e88db8f69a252aaca039bf0ebafb7d5b104555de117c534dc5b2641cc0fe6398f666d158c26bd801031fdb45936cfd2630b96af324957d89f5992c1baea13437d74613d5fd4bc124b721e6b3f53c62dd87988bb3ce8a02b177d3062edcb213e325de6c90bc9a199f16a0c26510d2769f310035e292cdaaa,
    0xc2e7685c33e17df035dd5a3da712bb63242e290f6bb36877b1aa489e2a8b08a71295f9bd7d581ab8d0fdaf8f4426dc79d726127da92ad5939f8e599b32d779ebf50066c003439a2bce1a42999d424158d18fdec92b5a50e3a66055af2c4cea780ac5183afd10257045e6a603df891b27c918c02bdf66c9c2e018c79ca2af02da927ea05870ae1366a9f72816eec7eefabba09adc53c1f3ba07d9d9856becf18579876bd3] (by decide +kernel),
   curved gateData200.1 gateData200.2 [0xec2da4d8d21082e9e5b7810cfbb09507ce1e15391a4af6cef4d7a3bc6d8e713a03c51c3a9900aeeeec86b0358b7c0afbc2c01991f2cd1ec4fb8fbdfb5663ddf94821503859330de8ecb2bb6b68220683cd20899755e623969d6cc928c645ffb6106f9e6aa6aa1d7b599bfb760386e6a7f12c536e10044c2ffff645ae87982575b329736bf97e8f0c16351422b8c9d33572b6811d8ae2f567fe72019fdb39336e36a78ec3e4c8cefb0948a8c770b72b4473d0cb526a9ffe991374,
    0xf4777abf7a40d58cc8fbeff74c5d32997dba25a00baea0647d22b0607ae136c92d3354d4acfddaa35a4c8445b8a8a2c48b049435a0dccaf90f2ef0f878fc035ee2aa5c31ffc4b679d5fef4c3c2aa2d814d4bf5009f4df1cae7033b922d94f592461fbbb0a4f9185278f007aa9045b2592f1b85a18b04e33df933e8a681ff5f6f74f3c946cade3194972ed9e57427c1079cd55f70f95f8acb1a8fbff8b7fc40864c68badc47070a10f6b007f8ca48eb3c13af1d4ed20cc097a36e,
    0x7af3c71b1096e835ff3a4ace6031eedcc8b7a01fc5e89977439c37c7b396d36891e3cb2ac2207a3ae769593a9ecfb1ae0c9fedaf01e255bb044050c6f258628452aa287a94595e7d7069fb3d56146f12ed12b1e9186322173b54cddbc90475e783a032128036d6e213a7a27dafd713b83bbd7323cc9d7b7826e001dc266c1abb1fe5294b2a289bd89b06814a8e9961d0f461f7c74f03a60e7ab6ba17710eacc34d9ff986c52b9615eb7d951d08a80c4fac,
    0x16854bc4148199bf36a51c4fa1f5fe9b9c3a4543096ffb715ac9821dc3ec5272f960bceffb9107f58c93080b18dcaec501e366ff5c2ed4fa398e7788dc96472779418ac917aa0fa774ac4ce9ee9cb77c82d619989cff7ebf455e52c86ea13dda2fc504bb1fd8e3aace2db6ee11c2e011782984c92efd6d996fc5ccbf179996b21cb5acc22954a26c162484f92056038ddd61] (by decide +kernel),
   curved gateData201.1 gateData201.2 [0x11ae31b4ebc8b77400a097af7bdf8d15a694546acd5b1ed94250e17514f206495196f8b3b90d397d2ca6f17b40f020f641aa3f95ee918c6b43082c78b5a75ca4a7e4f57f0ff46eafdb1e19126c34656e391314ea2fc8cd71b0adda68d9a4716aecc25b639236f63ac9d952842b8e4c0290172bef7600660b92cc96ac128ed48b321a015715379a18a9791dfe1359e78ea7c174dd2a7659667bed358462f0d3e6de0b2d8d9b8c25c13c66cd27899d4e455d6ec20518b83f93cfb9fd7ec99cd184a09765d207739c797aa665978806ffc4fd317b9d28c870c2c284278e1f06dc,
    0x5decb32531bf4d8081fcd07c5c81281dac5700164b7b91403717853305f4bf428e8e1fc2f6b21642cc6263184c6b1ae40d9d227479bee79acc6e5874a9170aa2ae934095c2ee5ed3b77062abe398b1accd5b2072568760dabdca6f81dedee75978ece03c6e46ca061bb88de193f135ceea2e1013bee3fbf2c650dae012d1d59ce1ba8c6710f34225869e9051e590a91c0094c16da140564f35b975ce15d160f596ffc1e7274b45ebc2943b731617042d85327d55ff9695d226e55521afb1fabeacaff654cf589bb6ff6388a78f11e1ec9a,
    0x2e128487607d47b8de0329ee6d3720f62704e7ce6312f4d442aa08b8a860a94d37fccc2b32358f46df1d93c02c6f60eb521809c70ca1eb6af728c943a59c82821bea0ab142e2d2e9178a2c21821d1f7169d339807a0a4fe36ff69ea6a0b90e993e5781ef8997cdca6464ec78d30d8d2fcd9251dc3c16b1bbd3275b3061e746088ab1ece895913b24e75d79d1674c9c8436908e4515ab9ce9366ecdf84a2a5a1ed3acd08ff5ea61cb74aff9ef254ed067b84b840bb881234a96ea738b2af0d2e8157abfa411f1a406,
    0x1ef40b56868dfe69d4dabaa86aeb5404de6a5040371f34af581b2a9f1913381aca276796b3f105173a784faa85bd918c222472580079330d26ffba82a6217bce18af96f31bb7431a3b340a236c44476aea6979c0f4852081ee2dd65e6a5d75a5e9a2bc633336bb0ece4759a6442d2ed453f21fd718f9cd5aee3e3abe6f8934b1d61f12488fef5f25cf4e8e2b2249e75639ee029ee8836be765e2df2928b967370d2182b81f12e248c2f4d4f89d33e41d8d5bf,
    0x165da458973c00c27dc69df36a64b60bd554cd61b91c968c4a95716b610d5fac0dbd715845077cd8c5de5e090568c5d649899dc4b30375368bd35269ccbd03f99f4a27cf98c5286182a3cd56a631d9f84e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch188:TileBundle
    (Certified 90 99 (cell 590043605120768))
    (Certified 90 99 (cell 680047205120512))
    (Certified 90 99 (cell 365025606401024))
    (Certified 90 99 (cell 410029206401024)) :=
  ⟨curved gateData200.1 gateData200.2 [0xc4cc8e67561ae217e8623836dde1f7e8458466886d3248bce731a1e3c24b42679ae4fad55a55543459389fc7be4295e3857ea812959c242beb9182f3f4f70402c5550f4f66921092c588a4f882d76561fcd4cc7efe8b01560c7910b4bacea2c5197b456a1a146861854e4dae3d8ac33c1178a6e3b19663dcdef6cdad081f5a6599402c86b193abace60351e3042c07dc52c1696faa0bdcedb7892b65789ee38ed73873b319c831a3e231cc4a99b9a7dc36b084dee222caa5b95fdaf6c041e3b8072a5512d7e053d36ee12a1735699477ab2541487c0b023d32dc,
    0x41a20df27faac14b3eb0deec95a5637d937a34cccdbbe88a5a0f150881e63d5f961bfdc307dd85e67719917410c7b155861bfd059e62d10ca449498c6d582b411d0135861dbac3e4e08e2f140f9a57ee4f0d588b6646c2b8e9def6ec05d91e9c840768204ee3d179040bd739950bc7f4901063d680e35ac66204e599c492dfa6e44f0ccefe6c4dc2349dd8a4ad95b2787d7a280497bcf94a7e6791024d8e492f3e10f60cdcac122ccb8817444025f5a142e7da62b61b327418c25aa94fe02a5e47503d81dabd6e0fda31e8a90,
    0x16c18146ab80ef6c1487bd2a7eda76de7d8d93d901b389c2fc959e89e129f5212976d8ec44582030340260d3ffd0b18f4010ed5b304b4b4dea67dd390cd4d512a7ecf5306370ee6953dd0bf4cbdfff14105f682ba4262d1ab02937bd340094c52d27d0016248ee541f0d048393855eae1da6e1ea196b0d321d2ddcf8ede07f9f56495d3b9d7df980b7c188015ba104ac09365a3974ac9a6026f017b79f8a644cfdc05a014376be0c368eaf0be40efc7c244d8a8afafc6f1ba54f527fa78f00,
    0x28042ba4f0ac7c0b1ca6a8d0ea54f794aad811d3cd838dc8cc0d0af7e09bcd6bb68cf628bd4f10a234b3581fc562c0db50db26812c39bbff0ee93fb90d9c9490084f471c3dd7810682773cf78afd2a55d9f5899ff3081444a8ef31191c5e809848b8c0a7bbf85dd6feed5d8a] (by decide +kernel),
   curved gateData199.1 gateData199.2 [0x369a00bf35c1155ef00c321baef9d962a03cc0920363472cafd35e8244ba229fb5994c0bd718b0099d8d6d4ac9e12f2ac1778bc1c00c2afa5d8c0d70cc8afba36908035ca09e54b8e8b8c48483b4f97438455dfcb96eee87cc43d7b92df003e0fd41279c0e77f6bca1ec35cc16f0a5afacdf4cb3b877e082f733efb34939504eb2aaab9a71fe28b0f78169633fedede7641b1b33a9b7096b9b05577e001b68ebbf22a176f616f4506073e1fa00882ed0d603a95c2c1a1e746739aac9b36ea80821c8d9cf9a89e57d76a59c0c65496a023270d75c2bb9c913d2ff2faafd783486c04968caeccd26535ba7f967a,
    0x510272f965b3eeac6294f66ddcd34e0a89413aa89c25bf1c72ea6ffef89331fa9078e7dbe0a2c73bb2c0fbff2e5a77749c7b2e8d851bb79f2fc6049f0c7f44c384fc0c97460640bbc529ca48d8fc98e65a50409e217ba0353705660cb6e254637387120d5f46ac7871fc99d6575255219b1693cfa4a7c4797caeb6fad5a37f7cac2cb14579c62ed6824558fe8b070d0398c9efe0f0f534eb32180eb24a74e48e10e341651d7fb74334a4ab8bd2d9b23a91fb8b81eb315c7785eceecdad1370cac9a9a5f19851b24b0d29db3ebd24bd4264a9f99cdba6baa204f0f07d1242681ce392a5f0fbc3fe493701f58bc14b8fade2,
    0x5f3ee579e37f14ca423769bca5a499952fa1e440744284648f12acaea7117280d5d2f95a9fc3e34872bbddb35532eadd7ff4e0d7c9d230bd2a9bfd4c4a6fb9a0752255945cfe4bd7c682f41ca1ddb8f7be5323c3103fe11207ac38a3acbfc32ecfcb32437cb85e7510f48919e039564c428d7d9bd7d2cebcd28d5afa92bca250116ea46d35e0a3b7d46336d9bd2810767a58f82bf4a597afd2cb80c2eae4954bcbecc0f5c64998c5ff94dedf00c755ab13620b19dccf442d217a4a2fd1f6770648941d61aced10ef5de0d5eaccee928c9c,
    0x2f646da2354648bd7df65d6f7b83f702cdc78844716358774d49b6e606cd2d3ff76c410311dbca18b1a876ed178d3f6f14f8dfa57e5f78c478a2d21869c0486f48a225a3b87658a116661800b7094361a8b23ec536e51b98f9f2751fbb543519ce96d9a3b35bc32177cb9076e219d79c4371f741a50f23bb1e7b7ef51646204671b50b0acb4db00f6e5c9cf0412ffed1b9960d5d87ba27aeb0019eb5e6199a74c8e385013fc5733605a8ec6fd8c8933f730a658c02622729bbacf072060ff5ee8e3642bca35d9154,
    0xa981917b7a3d6d2fd91485da59752b140b3b66d33b44c0eb0a8555359ad0bf6bc45069c9392a73deb3fceac847c32302e9eb7f91f9f0fd25e8a9a03d1ba20b0a58e838d3fb1aca8e18f5a6cbcc6d2c70e65d099a59a97a9f0a31ddbb5b2b16144d0c8645de77f041445123761c557907f39c07d831a59fe8c5dbbc753f853a99a6c889b4f2cfd02d56008d100e1952c2a1138c1e4e1b1efa990c841f830f743d86a4d8ed5,
    0xc518f87eaee394850f7b5678f76ee77b3d259e319099ed3627e8568be7c3e9f4f008123c7e349586a7c8661728f0cc4289fe7f8d37a] (by decide +kernel),
   curved 0x205f144905ee03142e312bb5cc82956e7ce9eb659c197428e6b0b6e8208dcc69b06589ce9ae6ee89c55e4264dbf382cc0ce000e464d09735c672c56b24305 0xe6dff4d158925245975a0a9c7 [0xc4b71e15df94c3a1c914e1c7fdf858e06dfe56d90a3eeb5bdff16429646c4d97272468c2e46c592c3605a42f832ffd4668fb83308231a111ce07cfaee0427440ddacdcb182354b3767e890bd37cbe87dae543cdb6f184ddbd664c2abf20b43b29b8bb14873a5537013066cb5bfc642f3a3da143732ec93b9cebcec1b71a232a2498b2b5a4d2bd76d3126f2f542fdc1ec7dc11a91b309e61612798a5d22441ca206fcd124a73579994d34843f444efc478c10cf008448ffa6daaa,
    0xc8fbdcfae23668a5e61011283cb301a9e62f2de366b05c6e9e49638b408071a09425aef567a291532f5a4b0256355bdcb040d908f24f431fa1c99e4d3662688e94504e8cdb9ea721f2a47d390fcdfd1b5077e796716930123404dde0157caa652a1b2623a86762bf1f0f89e6ca43860106e184564ed4a68d8e10991b4fdd4b490209d2ea9714a4ea52c3eaed4fa6f1399fa7c1abfab16d2abfcfc208c19a9410cbbd5f76a581670151c088dc2c3f7a7d9f6ea618c8e97f5abd04,
    0x8d204f5cdcb5029e378225d5535ae06697d92e6e86e8fabd46659b13f749f26d69177546da2aa0de6f3c8d795519200075bb535a9ee9f458431db3aba9bbcecb66e1256bdc295e746076fc2a795938ffcb3a49c596491fe75e39ec9ba8cbc874b414d0a0a5202b982e7fb5208a2bb8db0fa0ce2f505c61bc49a431f12012763552c97171dbb494fc1b97b254dc3abeaac2d124b040be143fbaf1cfb4d3267b1371b3d84dfc23e1b6b210fe7794ee65f86c4654c1c9e,
    0x65e9e4a234484509e32642f417d13cfec1736a62d9311070f9851b258d1a721969a69dc34b1b7b9ff84c126bf4653ff8bf8afce625e27ec403826955f52fbba5fb331a2075d74e14cd545469a588d32f266dc0b10f8fe0e3069de82b925541a62e4dfa5867cfafa3041baeb26a3f26b155c8c0f244425c9d927088a865d5147cbdb0766a0781a5ef73609fbc72bb80fefbe78560ea1ffddc6cb0c6c6266967d17ee692991868a9aab1d292ddd324a030aa,
    0x4cc10cf6e057aeb2387ef7f0b4c4b29454da990ea9d9cb3168014542a13c499089d59a4d9e35596e967544aebf125eea9f06d92df7fa36b6a6188779982a6cc16d83b7f4d26b3d853fbe099d3da5972f4ae32a345ca3ac583cae4dfc74cff9e77e2bed967fe3ab5a2050dd0001eb4d6de115e493268bf3c4c07bf9a5a1378a4baade6dbe1952a447126f434926764194bc76b4f23572f40563f463645dfa34f00b314a3f2755d8e9887c625da,
    0x7804f190cded7bdd053df5025f73aec532f230555649e7d3f138c4eb742829419fc8152823a0db7574dec3cd3136dc0026c9d294dfede95e43e1e49db52bd240ac9c9644ed2723f60a8595baabbf04c97ac01da47306af26fa498d7ef57fb21351bccaa0efef166a1f2d6028e] (by decide +kernel),
   curved gateData197.1 gateData197.2 [0x17c2d8b2b20a6d5db6b5ad3c03eb693ac438e47cde4fd7c645bb7c07c42b5a4adb5d8e1c3c3359e0e47e7cd4482ff8d0b3d8e19989ae440e524bc55762c5294ae63b9588b84077e4d44ceb6864a8698c2c0c28f4ebe765b3661ae4605801aa1f819064dc5401b616c2b930cdba3f9af9329741e7163400cbc3eef5557482dc4006d6f3710c29dc527b6f7732b6dd0e216227de0a245571334745d7424adad79fb96d7f459b581abc6bcb4a47aeff1294eaee5a92a34442edc6c768657fc5c1590937f42655c8414534b98b82904e35a4302d43b115190bf6e96212238c50dbb0d3cef58,
    0x7e1c9ba80ebd9c333ac6d7f45998c3ac039284d32a63dc203a344923fcf21ac286451cd06cf156c8aa3c0c4f13901b9a5894c2fedea8415921093185e2fea1d558499d89d65d9853a4aaf5a4d1e56de7407775833f9e5da4cdf28d969c699c31958899efe5bba0c008fbfd81e36cef3fc02e25fdb2b3612cb293ddeee15a583a636e5d1bc556136c36381a7edc36796af6e73441c00f282a5ea4d9eda364de394a2eb1391a033fb1eeddb0b6d12865575be3939c784fddd7fa010cf1bb962c9c37cb98f1197f0ccd307fe1f7f5145f49874f3261f22,
    0x3dca1285a9926f95dd1e1db0da8368fc8299e912f70363c73a92b1c7986ce5401a45f77d3dcc2b30b03b2829bb4131b2a07c05d581fda972166ca56f0bc27394d162c53fe5c77bb721d7180a791b704195dea367ea8bc855c081ccb5a7488f15b7ebab745f4bf104bb29f7d811544fa9ebc164166336edc1742d9337fdc4ccb177c6b9ad58a7dc88cbe6d3b4beb457733565f96c76ed7953340fbf3f550bb90ed99770cad644013444ea30f136bb77b28b85336170689f9b56459465b6b73e6fbb44ca8d405b380fe992e3066,
    0x1eb77eef9d321414be596a482761ba2a5bbd0076c117431acd6dd36257e1a64cb9dd56960ac779bf07cdf8ec3aeb5d8a1fb88e21834b4589e3040a334e7f930b19684eb59985a01f4276e5b96d5d4e8d54b6204517c0c7513d437b6b2bdfe36c120532f0f716be0dc98926757c570b6c283ed6720961bc63c19e41555f10474e0d814d451c69152f089b5371b1fc9be295e0fbb39bbb1bf5a6eb9d43950a23701a41a6f38da21044144ba49dca8304ca5168e6755016528d09605849b121b6dbbba6544,
    0x14ecfd1c17d9f280230f6dc4033790d4803c2eb1007ec54fdd9eda7a8f8ec0e9b1b1e961b8a0bb15727fe8cbdb3b4e704d5b4bf9da12c21fce9908d5dd047574612ac41eeed333b00d748f7967bbdb8199bfd55e0326e33ab6c7759d31fe67b8057aa40b2750bbb291d6db8b58f82ea5432986642eca26266adb9196c77689f1f0cbb77817a9f275fdf376fab6f36082448537c6d0c396281ceb6f124cdd12f3282ad753247750487721d563d3e7,
    0x80fdfc742061a1815da2d8a9522ba921e9cf112f40d4f11afcec4876a1d04f4861e3c4f3c77a2bf05ab3f526d9afe22bd5749ff8591118e57d48ed00fd3fc6ed52c0c801939ab1e] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch189:TileBundle
    (Certified 90 99 (cell 410025607681280))
    (Certified 90 99 (cell 455032806401024))
    (Certified 90 99 (cell 500036406401024))
    (Certified 90 99 (cell 500032807681280)) :=
  ⟨curved gateData197.1 gateData197.2 [0x461e0dee75b66df7bf40af8ec24d554ea8e0258d90d026056d2f84284d258294081522abd011cd620096f292d6040103c4285e0c126213aa3bf4b5d5e35be0b93bde08c319cf9a57f62eb1e4915101a9a4de566130e59be1e92d5dfcc09c86168b1b048b86739af128cc47484a2fcce6d90f4d4dbbfe8419069a7d14957a5b34327a2f12982c939f1dfeeed6eed130d4c9048b85e857a6560b710990f087292c5d30d8c6b59420078cd834b6dd296e952a71406712057fe95526f0f9e73678e1b8000b4dfbae72bb850d74b294f7c81bd463f633085e38f151329502c291246d8afa47f827c05200eb71879b8d9d3e4a0c,
    0xaf9740662d885ba66b65c866b2dade10865a36cb5516fbe85d09f435db1c7f77094905f43b66f18faabf437b7bd978629088c49990c6381847acc98f262a62f34f2900628f51f979c52beb7d0baabcce0687667bd3e8ac0f47a6d5a24df518477c7bb12b8c0d75807ab6fe55e2f143fe60a2257ba35455218ec3ac3c44fe97948a5b8e20d0e145f1710b1505098ba2036ef04faf480c7227f7c9028f998808bf4dbaf7914ecda5cec5509b121f30768066be9f00692fb2bcba9adf6c11d7c46999b866d50cc010b50e9e55579e6521dffde05d6f5937cab19050,
    0x28917177fce64fdec84851db1578f676d2599b95b616555cd6e4841d1eebb35be1809c287409622b2199463634df44bf957875a40d3da65299bcb02129e467eb9f56225c6e89b3b004e8703011b5f5340e8da139fcc8d485da907ef26b784a5f68488c22faab5105005d55d3d8e7f67b156f97d959e554159b95ce1720a91e9d4fb6b368b324fda7085f9b61691233f8ad0e6aeee3f00e42df1b779d16cb6626e0b127d580bc8b7b669d9cdd6960b81b053626ccf2d50f48692837b54b9d639342e2eec20ada08ba,
    0x147b1ab39c6a319d321405f37939511388ad06c81cfc6d46bb59857c3db977dbbe73ccf4764b7e1bcd40aa0d9cc2e742e33631f887d3686984063cc5a52c07d8c0a673717c6cfc509edd46fe19237e0794370ab91ae9ef6dcf3feaee7562880bdac75bb1f196f161617b7ad2a2297f9673c18f0143c297f83fc0f53cb3ff1c6e4dd8406439c080d40939d1ed17135abba50f12125cf8b0947f88401947f47506aac1ec27dd1377699faae0ef72d9f998af3d8d1f8d2c23d5e9f9228190bbf4,
    0xdf80bdacaa8507406a3ffb667469b29a5ebb905487f6f07982365fdf5069d9af0454c28db8f5f51f7e125e9daa0becaff07346713cbc78cbd245c07bec44fd892ec22ef2d3f553b40d15395bd7bd1fa23ebbf2575f5860f8713de50e4cb9c1b2553bb710fafd6748eb65da63c71d855632d44dec9087df49de9cb8fe01d745450964659d115a2245fe4a41140300b63f7036de2f32a9507e9a622401233d99d84b6d04d92848361f21,
    0x1907e408a2955c1841229310fd1dcb3db920f61f752559481d712e463e807d5430f92aec5d70c24b782edeca1179948cb71a3704507eed7b9d892ebf531fe] (by decide +kernel),
   curved gateData198.1 gateData198.2 [0x32fbad435ba1c2da45a77c4b22feec507f31bca931adca4449e804f65c1280e7972b516ed51707e2edf1826a6ba951f420f38983089b964e3c47afa0d1218704e327cc1914078a37c40a08766ca6ada2c958f1a65931c6b37d3a97fa01ed4200a0e222461939641ea95daab29c55bf41cf500920151e2741d063e6e3c156ceb145095786ab13cd816c9bf808ef54c96a4669fa0d11188242d559ba54e0887d723c7efb8b7886f90fd9d3c80d54a33ae606b1e95be89a11ee8ea18ae47a34459d38a341d147637d5dea4cd6dc7cc89a3efbd6e5832cb14dc8492b029dbf3ff7a0e1f2a6954cd624f1c02a9e194,
    0xba100cfcbc467bb7e27d8319b7cabe62500b66d32ce605781a65ceb31064515e68fb90312e44aaddfc21777625f632fb15f7e947e3238f00bcf2f1d54247996f63c4286de6ee7c38ba5a61fd87cd385fad5c698097850e2a3de9fe285b58864905bd587b2456505c15bc8185a6def9b0c759da7dd5b2d00472d3d755417b408c5d13f7cc70d6cc55af78760cef66670bcc335c105818c5d6960660dc32b6bbf7d2785362421cfef83826c6087edbc8e6803e6a3679509e96162a2ee9e80c418674d8f244aa2ed97ec3b43539133879175bad84029b22deefa27c,
    0x3e37b2d8d03464da83d60b8de5035dd797b551871884f204ea3dc113d94628963a7274a528db49aacd46a6a9c54d07c33bb6841e24fd1ac01bc78c713d533044c982366c7fb2487e4bc2e469526fdce9cee1eb77116626268471bc30a7b31c82fb2b0cfda703b3046b4a5f5e97bf6a43217fbd487baa5cdb6cd088b81666b3d0ad4399798ee0d32256af1bed91ae549c479f80915e2e5397056bd9a6763d8655e3582513ff72e232833fb4f0e2dc56e59a10eaf33498180658a12c34735a23184b26d9ff24b800321eb86a4e4,
    0x1f266ce452f112f2c50b80a99c5f0cd99ded8a55a842f987e0a455a2fe994751383995ee83547d88516e7f0776bc8ae4965dd0a89812a7fa2e12e48ec892960f087ca0ecdf32f773040688de9c6f753287969ef68a5f85b0802dcc971585e244b2a7294ef6b87498131649ef85a7d37a7018195c4f6d82bc5506c771d3cdca6d5d04b16efc60b52cfc8680067e9d4709d6da9169b6cebeb26337a51f4c4e7591c2ecf453fb80b4e7faf5de0c2b43cd130f3f3bfcd986133f571459f2bbdb91ddaf6440a,
    0xa3edf320d74a842a8969ba14e16aafa61e155fd82f3de96702601ed047d49da1fb571272b511843e6b137b5fce9b19e795f4681e7b6d0071075538b32d059205df5696950e7814a1308c263c5f59a8d7f46ca18a3cce4cb854bea8071b7d2342f7b05225078e97dde70d50e4c2a6f94265ea861836bcd17032839638d2a2ab595bf2716df5be998cf422ac314dc821e6820cd55948d661f1b0bba47bdadb893d1a640e4ad,
    0x21325bf817da0786f8c7031aa89bc0c9c1b23fa63a1464d3d18db2cda7f9394d4060768e8be0a00bbc6ab05faf61bacc04c9098e71e] (by decide +kernel),
   curved gateData196.1 gateData196.2 [0x236f8f25f1d5e307fad93ae395054dbe7261bbf1134d4ea2ad9ddd1ba94a48e198322c9d2313c888c8fd626571ce8ba1ab56409ce79e5299eeac2105cba23bb01700f52dfb6342cbbdd2f2a6e68d4045ce39da3058d9b95a75d49b0330417fe3c1b81cbdfb8c09bb076bee974f10ece4df5b8941f4153ee7904e661832fe56881be4afa5993054f90d74549ca9cf140b273e3a0c91431ec9af35a5c3c88646cdd7c394b8d6a269481f91490b203661a4ecfc4a832a5971cd7c7a90018551f22128a0d822c342767189585cbb1009c6332f25c47cdd0f8b5f448e08518cc55b62fba24123584bb0b8,
    0x58c49b947d2f8e53db9ce229c9a038d9a64bce3fb6ae1cde68062d5de7b21037af4f917d98526e112c36e0c4b2c0b054623f8cab76df3cdb398c755d49d2e310282221d63499c37b2b9bc4f92d589f056f1b3079c5469a5cda476338ef0df53e8f518685822a113755fbe08c1aeddcb89c55c23d6bb101a0e67e1bb3ab59558ec0836ba1517dcd00697a687f653510e54911085d3b20ff0162711bdbb52f7c685697f7a802788042cbd8d6af847aabe7a11cd81aaf2801456df0e62d16f566cbf940efc9e02e2d422c4c60c8c8cb04847e,
    0x2bf36313dd11b7e498f5bed00e3a6e073353fa21e21810c0bfd655b69e38599f5a89453a465d1723c9efa9255b221123dc055073c548067f47e29aacd350d9295ff63205376eaac9bbe144ed6d0358fb1d5b1327f123e1c4001dcae7881560f3690ffc2e7a957a62cb0feff8c4d59c4c3e7cc8b5b2bbdeb254cf1641cfc573555655cdc073926fd52bbe9aa31b28ea68ab4469c3f271a95d90b3043dade18944249fd3e7e8afc3d0b1451ed9fdc9dd99f2b76791c8ad08461f2e306f3c6799ccae3331f4a2da5608,
    0x2a689ff4d82470a203c0cb7cab9a9b53bff50653fa5a44bcdde231f06e4d9f0801e411a731437ed45f7596e90a58790e437ed54488ece59a3e6721071e3030758dd1717d2538df3a7ebb8df64ea607ed9c26f79e6b921cf13b3a731da23a461b8078ce6aad253a8ed304896097f520bec479be03965e7b17858af19b5e612c3cf7e63c34b01d82a58c76b32b5978d31d0ff48b6cdc704978977856446104ce5df94985c7a012d22eb328014c8b42b6fb95f3d17e03dcd7,
    0x3de8ad76775f099e7db735c58bc6843920634305066f322a903adc6344db3e82500bdb03de15c606c88232a12b3728ca7602d56e85e2aa92a7ced77acd9007ea15c855647a86c2daa34587858f2388abd634af5cd2] (by decide +kernel),
   curved gateData196.1 gateData196.2 [0x314807416b98e0f965296f7a4687904b75cbb1fb24e823f849b5731c655d9a757bfdcb9e8b1c8825c6d02d391234aa678ca9d622d2eb2209f232f41586a9d65f2e8a4f6153bff1eed62a82955f2b4ea7434f10843fcc84465fcace0fa5ddbb0bb1e30a033e635fcb419e074f35f1fd2b9c1b57888be7ff7847897d31f71b6f79219ec3405ba06e37fdfdeb7262dbf5376c90c5f918124eff2ecf384b3d1f80944e51a5b4a7ccfa0f8ebda6d7874a1d9f6e297c616810e834b2bf73fd9050b4a5ad8d739294df01b515c7030300dd4c22968c972d954632d82e3b1f1d33b793613854c0a91a6472aebeeb0ad98,
    0x7b939567a5134a5319a742cef42fcd069c654f9b9ada901aa60e02f7be26c366367604505f03d0e20c1fb5192e0ed27db460768db88e51d2504471cb7a6f22093ed191a9d8825f74781edceb6909dc220e2605baf39e668123eabd1a62ac516ca7c618b1e61f4a4b526066242edd63eb47ad2aeb49657f552010c0997a3c2a2f2ce69b3718c30886d64d76cb35eeb9fbdd082b73dfd7825bfb3ccd3a44129346737db9b001ee7013502758dba095f56b0a74472d7d887a785b5a92c1ae0cf1d08ea92e4bdbb2e118f55c013e7f28e3fcb5549c4d15a,
    0x29c7365976eb42520dbcd9a63b047c7f9227deee51e3953e9b4c42fb27fa77992b1ec4eb3726a74133c005f2455d2a64ffd4c647a63252567aae6ca20fc1b1282fec08af28f0895e96a2e73e69c2beaa00bdddae4cfdd3ed6101885c73bbbe070af4d8d552097ed90765eb08fd00f7f8184b52f7be0f8d60dacc75f9ff4ee9711a1ed07495705f434a4aa7f37a38dfc1639732d64e757c51c1e80b8b02627bd1b09f0983e714cfa073d7aa2c0715638895f3c99004b4e355c3b69e35b81ac1f1e3b9af48b82d988c,
    0xa088fdf1fb251672898802ba016d6d284be9d2e1f475948d7301ead53903eb70c3eb1d924efba0cd15c760d93e0f4441b8de1ad8bca63835179642565a029cee940308028909fc95f615c50ff69f56f7ca60065b21fda0baff09bbbd57eae2d5877f542848f0a0506e2d66b830a1779a11c1745bebec27b9219de419556b857598f4c10cc7226a8bcf57aa1d82591ea7a799348ebdcd0c2be7977e22b34038cefdaa6a537b3e123de80243b848fdd90cdf525972792,
    0x12545544b1d4d8079c0a5e287dcefc5c4daa5ce9c0b3d990329b9e838f6d2d50a1fdde2420035bc13ee9d31dbd3802478b66ca06a697cd0b9b59175971b4cf9a5601c30a446aad77a0bf75d6be56f8718af0da5b71de] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch190:TileBundle
    (Certified 90 99 (cell 410025610241536))
    (Certified 90 99 (cell 500032810241536))
    (Certified 90 99 (cell 545040006401024))
    (Certified 90 99 (cell 590043606401024)) :=
  ⟨curved gateData197.1 gateData197.2 [0x379186bc2b84ea55b629039b43fff71c143bda18efeec9c9d578f8ecf94f846bc370bacee2719da259f8bedbcc3e2208057c10122ac0e497ee77dcf0953f54b0e01751eade37d08e66da602e15014e340fa0ef4a9589df1ccd2de80a511ffef2c4ec49b54999093fc26fb9dcc1755fb4051b3423293d98d7dd691fe6371f033970066c16ab9cdf822fb244c6edfa1fc88db1085341576b9ffa73fc9deeeb4293a5118a7d423121e50d86f8c93b1345427f21392954dca4f0e0a04241e6a99d24c35ca93c45a1985ebbab60b3a,
    0xd4519b6a9a8caef781d1c96b26bae786705e8fbe4fc926e659ee937d08559a0da6b4adedd0eb3753016973f4dc8a0249c1e4895b475f34f6a7a414d81827a1fe6326298269d11b071464095e2e1fa1e1b3f76856e4d5654a63691ef755382d456dbd44ae1d8ba61dee0a7905d00d540161e6aeb81e5be93b7d893ed732a26e2d6884fdc9a2f77abd8cac3cfef6cccba55423c848faf45bd17e7b4241fa00378a335fce39e6816d9ddd367768cf8eaf542c37cf4c9aa67b0a828a,
    0x9af0ea110091ce697cbed5a3104a0c95f6a71e9684cb1ccbd3070ce4b7d28f4b28899c21e70929ccac1dd7f12f855558c1c3a6cf019e3430ccc2a2c29c2a71d5a9157c5f0aaba0d6f517e808baa8a6297bf574782b6a236025f2e03253a6572213c52f706f2b80e4308843caae64c8862a] (by decide +kernel),
   curved gateData196.1 gateData196.2 [0x3f25fe2ccf2455d686bc162be75eb1d070373df3e4f013c2ec5b3e642104d839b351eb7683fc87ae2c289ae0962320dab0091138fe301474f7ccab60715e3268481f712c1e3a955e9697150b113611ae3d2d02973a0f87fb87ca33df52d53788d7dcfd1a0f48d4e7b233a7762f96ea9ca4bb8f7d9b09e6e9a542da2cbfaf6d32a2f1d7fb853b24df4601bb33c959a9847fc31ca8fe65dd4fc92b5707aa04637efd8c368e227808868fe7fc50e,
    0x1fe0cd0ebd3f2e08db665205ab424d4dc249a889500358a7988802014dc762dd34045dd45fd540d4f368746521dd20a956d031cdc8438903fbeb5a12ca9fe05734588c116b39f806a8e1479da22c028e1fd1d1017c8c7ec59e38a8a458f2b321c36dbae27da2b506b9eb5a537bb1647089a5a8e823f8c3271af48d492a71c3fa997654e536689e3af878cb2620d3e2722ef3216a691bb513f078f495341efbf92a37680,
    0x327c3317c1ca0faba6549a44e892c2f7431fe41e4165252635c6dfd5fc679eb87fac36d34b62b076e6c2469eb18a3a7ce7082883a76f525d46b11b0efe22a38fbcd3277fa56a6baf12be5bd8a7ee0a4087e3798a5fe0416f7a8c861748e162beb227796] (by decide +kernel),
   curved gateData201.1 gateData201.2 [0xba19c9d6fa142b2967089661df932d60d6fd74522484aff2878347e0aec1bfa6e6f85ddc680c7ca64e7665fb12224ebe97219fb7fd60f63ac2f8882f2928b1a3070395c95916d19fe292645af5c59039c8dd97cd17f27725c0c87fa5289670de16a2f950e6d83d2a68b77a460d779408c893359688000a47f0bf04510b99eff390bf6d45e77cb95b8a632c5f4354af5ca6cf272910a6ff7530fc25ab5b5b0793ba9d28c2a9b1a289959314e383524d1aed31f4216ab5cd63b02c2d9c18029e6d1263d41e7e54eb035fb6bbf342a0cd7b05c0ee575d3003aaf1e6,
    0x3e807c1092af9efc4a895157f4009cc9e18d35b4b21ef26ddb5733b5950708f687212e295cfa72e46429eb090169a7ab174b93c2b1771aa42ab2b8fa5af44207777991147af5ee87f08dfbf02c68514d1e8fbb7d8b64a1a7533e9165b96344b6af89575c43edd0fc455051817e46d0c46fb8a93e940c510da3a4813b97b25f3aaf8b25634ebce3e8ac565429bd6fe568325ee9eb803637004708a212d7483f81f3c4eeca4b604a77c1f884eed54ab3a0f4ea25bff2169694e2814a8b96e32cdd8d33e680b725a5b8a7d714e16,
    0x15c18304f3f997dede5190e745a30621fe432c7f18568a67b7e42f5e3e2782e7c70feb7ede5179abe591424cac835e8c3df789b3237b41f46fae740495a670e10e8f07d84bb1c079dc1d29f1d5b63d199f29eb61aa37db1c8a6f94b0898d01b10327662a35add3334ba9754ab0e730d33275ada5e7eb8e59819b506330d9e313ae62035e8674a8b1702b032c351ee19c650e1b2e371f1ae5b423e6c8f1eaa57f86822fdefcc69fbc4bde36c18c76556f20bb4451e6972a863e5174b69cedc8,
    0x7979c8dd4306022d2f7217851b32ffad3d52c7f262f4f35ce2a8af798b7cd9f602d60bb58042f887b2adde833316196314df87dfbb86c041fd7cbc870f08572a9f68636a4969f475c23882c34dd1cf20dac630deae8a04b2728798996b17ccd394abc3e3b3283b351fe790162] (by decide +kernel),
   curved gateData200.1 gateData200.2 [0x135d0063cc38e49774d0d6a84d4d362a00ceb3d2dcd2cdcceb98dc04b5ade537e8b5c627228325e3debd919f3fed220ea3b03ba4f171493ea73c27b138389dbe3525a161f0687795ce28304311eb616b1886094ad59f032079b6c9ed0abe670b2f1cdf2535dc9147e1a11f50ac3a64f084b2e16ca4c2c7f44fee6197de837dca86281b92ba059803a9b67428f4c272cb9dc6c6423556b4a1645a0529ae7f53b4c357003c58d16f64a56c2a36667b2bff22d6493c038d976f89e12aa3cbdb90,
    0x970a435eacafed59021f9133cdce71ac785b26dc471b76897c8571b573d3755215acacbb7519c96d3a47c47c6d95408c044d18399b7362cdc1c237c7322f290f73dc12914f106b6f545236f561b13973aca387076622c7f4b97eaeef46e627a0086727df6312dcfbc1a17951cc66eea138acaf20f5b755f4c8ddd764a7b9108eca026e00ff03d360455994e06aa88d3e61b842640a6f72ba66b7e6824e2caf82bd5a66a6fddad7202a34e8ef613b62d090c5170047e,
    0x656af968a71a9bb9ef45504b70352ad6ad0aa0d2ce366d1c6c23f4459a90c7ec0f30eda00c01b3eb1e8530c7d14a5db6744a9bdd86a2574af9f36a5e63b5d0a616dd97dc52984c66ec5691d03963748dfebf12acd4768462d1973d6cdafef5c21ce609b95754c18404aac101d69339397906f0d349ef01ee5882c410c5c6deb5fee0f1901d2a98d8c03c8a7a0b056b7934ffccc0ed1981b3f0a2b8a0ae6fa417,
    0x85d5b9b132e243468bfb639a965b5b3c9e845153eafa688993e5a77b9de62bb617b3e9c3e5deaf0efe416cfd4cc67f93a243583978b80851977fdf90dc58596343384fad25e5793a73f98a259cebfead6] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch191:TileBundle
    (Certified 90 99 (cell 590040007681280))
    (Certified 90 99 (cell 680047207681024))
    (Certified 90 99 (cell 680040010241536))
    (Certified 90 99 (cell 500025615362048)) :=
  ⟨curved gateData200.1 gateData200.2 [0x129762c7fb23bf1e834f5818e01101d53b7ba120a4b41c38868644e7a9918cc6cd13c27ebd67d8508beb093819edfa86f23b2678ae911b0b96b34cd86eab8ade5b7cc88f3aedc6cdbea7ba26ef95dd96e3030be5619068086a48c5ef2f6bd7a6c7572071adf6620b1f3dac8d6b94f35e774f8d0052715b587a9c05f06179c163e5d82e35cf9c2ea667e1304bb4ebcdcedfc6420fe8c0d4cdbb78fceb2f5d931d8bbb8469dff3710d59ab84cf10693f5676f9f1be50d6a279abb26c8df9536e,
    0x8d3e88cf6cf7c81d677992309b37f6e97dae5946e599425a08b962de3d13eff66456c8434a9947d2ecb5f7162234e99bef2cccb7a69ef3ba8a6b6b19a0dd5dc2c903a5e0c8f460b8c630bea92effa476667e61dceccccdfd94e4683a947e575054ae8f4ab33548c99ee1dc4f5514269b17f0541664b950b088c9776cec77c60104f12c0ad74d5c44dc06d9dda1289fa43775c0a22743db0ff8bbb90aca8cb0b2275874fede6d55f45de6ac14be53edb737f4948b738,
    0x462dbf7985ff880af6a924bb0a6addc7afd48867fa2e09ebedaf2031ca623db53ecce4b4da4e7eb8dfe867391551dd091a9254fc8955f5fac5f12439806ad77323c2ac2f8587a21f3736a4f348f2024ce5e05ff26d07849d9d39d7eceee9dba0936a7df194ce97f922c7520f4423aacdc6aa8f9cd439e61287ddc9ce613eac9ea4380c4804df9fa2a73e25bf6a8173567c2d508fe397122de2deec18f92a8492700e46843e47395cdbf9ed3d2,
    0x218f8d92c072169d70e23bddda404725bf292406cce44a23b4789041be43f862cfa6a75a90ccb458d4ac5ba0c3d51e556ff4d68e997d819eeaf818416ce1e1d0b905a46db094fb289fb37d1868f5ccbfba0b515b82826d6b213091afad255ec07ddd9da932234fd32167d4591cdb69c5394af9286c479f9b27c6e22446bebfec70c4ca4400190854892377f34c6ec441cc4ef] (by decide +kernel),
   curved gateData199.1 gateData199.2 [0xec902127afbedb5b24298bcca19bbf96ff05a564d9d97ac52a826533866afdaf86a102dabac46a01b6123f1ec2e8a19d905c71bac613d03adea0a52bd7315475887f93eaa3a988314d50ec0f6fe33eb39e269f01a6548e25a0d9301bf07bc1f1c184b301c6407865a13027e1f8127c7d2f7273831c77ce5457a331512ad515ef80a1592637928c7b7974ae87e75d57d1c950b77f6f6a0b5f1be2977c620b376a96cd1c11ef5cd194af042aadb4b77c719bc8df62b6db11044bef16fd32b3e24426ade480ba6280dd1bbed4ac5a7c9b0c1b1bd31b6da23e866c4c1899cd7b3c30ee8357ef3141e644e2c73d7bf375874b3d0d5ce70dae73a9b062d6e9a5c50,
    0x5ac4f7575b3850c6c195dcf5cb08a3833431801ff990da6e66610208cd21d36557da544cd203fac9eb0d73638e52d8cdf58a8837048663175b3f006c46fd8018a9bb88187171d69bbfa30d513df1171f1db5c11dd05f579956a5652769435f264e0e118381a0f3760ddf8888c2c82e36d0028a59fab9689547f31ff77b5cd88a1c56e62aded1dc1f2455bc58eb4616ab85e75b44b91f83f3dbf53db1e1f1a40a9c9846cfa9c30f6418d13c2f5286af83be3b5ea63ee5b3476415c0637275528e7bf1133d795fcad8d7c7ab171e312dc45a,
    0x1f5a029f48a060a4c1ceee78521ab23fe16e6c0c9504b1d9e243e030822e2e823c3d141bc61b8b989dce1c29c7c63d5ccd6992dad5e57f19feeb69c74e1b0283641eb21467c5d5bb699853cfbb7a698f258d5cc458497059a250412b5adec2c9225a556c4eeb487850ae1eb49d360a17515a1a9d6e92f05a3de615a5e2325dc5f4b465e963f6bb9ad3a71d1784018799f051f6e629b76d24742275efdd5b1b32a19f4c8b2db7d19b7e86043ef70ddfd5647847d8d53739c01d13f3f42ffd34d088a12ee,
    0x6a8a422f2b7e376d22148fdb2ed528cb7261c26ad9213365c4d2e156a4877e61c1bfbb1dd774237b92c3800ca29294aa33ecfee0ffbfe94c46967f694a3a52ad3b13e03c8206cf507010c1aa10e0937f815e998e783b7fdb8f77bd6199441adb19a7edc40af3f05c3977ae62e3ef4206944548f1cfe61de5cc0682078c1718e6a6c4beb949c0003fc35db871a] (by decide +kernel),
   curved gateData199.1 gateData199.2 [0xdcfc39e233eb88cac0849c162cfcf5a622a52355a04b8f25328d1a23e135447ffa53e265361b0ded676c1c49f9029ff40436b698bd3d16bd23192be39544f829e9d6aade42366b00e8a30deef08b2c521c7c241a864d8cd6dba57e2be6af450548ddd2a292dcf8bffdc1f6bb06f3e3ce602a5e6f83df4ffeb71ef3c7a50b6546f380fa0c60f5fee96c0fd06e16dd4daf2185d7afd1935ddb53823723e5aa2842e053ae0a615e583d826907fd52401f4efdba02548d23f4b96555511d234f5e3bef5af22272e0d558d6b3cf13327fcfb5f2bd7ca092b7af1ce0a5090413c95f1062e897728cb4900287c43dc6666a0387672686783ee01fda55ce99b25381e,
    0x1bd016c9da346b364aaee576b32d42d8f59975361ed4be61eba2c493fe8e568971183090e7fa65a62aaad43e6f3cbba43d29606c7d670d01bac7e3b3546efebc1a44ef1158b1007db84af54dc6502a2aa6025b7a887e55ad70eb244bc158fd8bb5fa62376d4c0ddbdbb7b81763444132b6809a7b7548057eb37daebec82a0efb76ac345d7d0b1ec5dcee047b9f79341d983699f3209884a4640c4f550d6146f0857c5d8de017ae0f36553ae1c67f9d0d60904585ae7cbae28085100729f239275f4341c,
    0x8cfedb9ad41c0ae0e85cd3d1ff5c67909bc62265a694857029c21a51a37120c189ddc271b44396fbb207a003c218fd426b00d6df82702550bcd223ea3979fcaf07d3387156f5d76848ffdf6ddfa87b60209c281e7484e858f7bf91fabc1038de5fc9438fd85fd024e73e39bd9e145def832f2b105c7d56f5b543c0a0a17e6316c8fc2409a7009496c8fa94b356eb4fade94237ada293ec31da95d2790f1f44ce90e69d27d,
    0x522b1366e87e7815b653662eeb8f2a3e802bd6aa6724e69246c22595709abcbbeca44c7d07dd8aee64cc7371bb3516af0055185815e7a068d91e0600ca5ae] (by decide +kernel),
   curved gateData196.1 gateData196.2 [0xcf1427c48dd893d6523355a585ea4f5a538d91dc292fde6c9fc3e502286fa05434337e1a9d4ffba1fbc0a72cac61ddd4c1b00a423296852f5cd72ae54ca1595af80b92f94b32bb8e614777b4aedca25d5325a00d4e9262af145d30bea8472f953069519353b0c69b2318038a5cb10b2f5ba9ba326d5395476dee8d4ae5e87d3713fbc08f7aef43430d668ecef1e2950035e75ae42f31387a6568,
    0x15f9922f1c403212854d7ba99d5e9fac0098dad358cdb722f6b0454d70dae497b6a2b6f902366e338eb528081c845f6931a1849ba8163d6fc89e35f2325312414df74bdbdbef4ce6202569963c503a81f8f6abe5dd1d052068832] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch192:TileBundle
    (Certified 90 99 (cell 680040015362048))
    (Certified 90 99 (cell 680025620483072))
    (Certified 90 99 (cell 830054405120000))
    (Certified 90 99 (cell 980066405120000)) :=
  ⟨curved gateData199.1 gateData199.2 [0x97f01b90a408b4b6e3e0242c97ee4ba5a97e3853b6fccb290e4d2b63fc3650562da2f0bb665be076d761b1fe31ba125ab4ba70e1fdc3a82161d786c87c82de5f33fb447e5d518c3bc4f751a53bda822e7066dfa6b865085b4df755584a802a4754fa764f8a74e7af125fbb5e8886d587d608959d24676f29a5512f6bc71a755fdcd460eba76b5a3a09cadf042475e8d93d0a1b091c4,
    0x1bff44984a6f0e40ba392470284ceb9825651a2c284f182a11c6b58f14d376e793c4d3b65f90264bde2b26440a9002beaf1bb488fee] (by decide +kernel),
   curved gateData199.1 gateData199.2 [0x2fd65cb5a914650f16672597b816caf281a5b0203b35477f8342fb8ae5f487147f8f445e01e6cf19db9e2aa5bf5bf641f75ee5a216e0083540bb86d1591f4f7abfa48f923ff5c8a7ed59cc603c5541076a0e68439df03f3fb17d87b3d4fe84dac8ae93979ad50033bbf76e35c4c8d3d374002b9529d68d] (by decide +kernel),
   curved gateData202.1 gateData202.2 [0xf7ada63781fb63c9ddc20a45bf087a1c331413e5d44afdf1e0814c94125ed930d1d09601dfb29bf2effc392dfce8df1bbb7614f5208dee9ecb7971cf6dcb54750747e86d59b5aeae1aa30347f765e028845bcf0fcb121e12a13be2e05f505eee2bb8560b9f65d8b13282cb1b577bef6c2ead3f88e698cc043807c76dd3fefa75f2f507c99baf2d766e2712d29b1de84a4c0abadf919b09e6bbf7b8541d5df94cb1c25e3d8d380b76d38f9fc133f7fbc0d1476c79b7bd2c6bbb97acb96f62a75247a8d85a0f17ba6cc3e7a58bff8b4604590e8ebd6b14f81b15c1ee31c66598a5a420cf2751c35ac34422a216b3737696455ff352d89abd927614f8d974962,
    0x1a59b10cc61a1beb6316a7e5a891398e433ae645c34ec5ea018aece1770a4e50d4d0b50c34f69c47dbc1d9a570284ff42166331627fb5c5b62c331875522776a23291cc43809f94195a95e94b199a32816597c8ffe2962a2c1a263d8c066ede8d37bef148de9eeaa16914fbb8f4821201ed9724a155e4eae1aa556467df5173dc7b6f4385f9dbda685c2d3053086f2a9354c86ccf0f8e1f885c8108936b0ff4e4d58a5336e83f73e8a62afcde1edc03a351b95ec43565901e047bb260b00d24e759450f0d796f15899ae6d516fbb07ce551918d53931868754e1ae6e833f2119caf5aa0,
    0x60812809601a38d860e2cc50dbe9e8b4c13362ffa8ad882b1daff890fefdd1878b3670f7f0a6ceb59aea946bd518378939e29b17f730ca076e824477a7c71627ddcf4e019be8af214839af6ef15942e793d01a9a5cf856d51cf46125d1812ab2250290089e6a8e672208b074894933bac6f2971d5f21c27b3a2c097d6250ec2b9bb3f00a922b80d7d47cf1da786e0900a21aa92b53e24c3981224f02ab48c1e3922523668917e4a266d674d2e0799964197bc7b7beb7ec4b2c047c39d0c993c41841384ca8ac06b1e550374fedabb476f0,
    0x171631b61690c674b4414d696b802f3dc750fbaf3c47d0c0a568a0753959197c611be5efcc8c4668af59cac531365836781c392e59447da8057be62455bcada417f67589f89ef1777b06b8f838dabc2da156c24690f37d83dfa533ec28d562cb68315c828f0deeffb2d54d854ef8778fc69120d46d7d6717741e185ed484eef61154d13b6e6ce79d5825eba6815bf39d90a69d695392849dcd438d542ecb0ddea6140deec9f24bf13af0f8e8478a846eab7dba8ecdf9859206143178f3182e,
    0x2ceb8a91a7832c96f1bc5776cd3e3eb6df56c5dec3657e2837d7d08329db40c0a29807b18c62a44826db76f0039925e0159f7a67a873ca11f9f6a8026502f01cdb2b03b6ebf291ac31cfb952317cb9a3ed59429d3eaa11d28c9466993411153ae394b18794c69f59e5afd97fe0fa9a32431035b554a1d5ba17784b6906fd7788aacf63e58fd054901a61d571e7c7333b695d] (by decide +kernel),
   curved gateData203.1 gateData203.2 [0x6a265b632b5dc0c9a7692593d1710f87c3b98534f3d9259294806d81f93884f4f8922a81e65b4591ed9ac51acba61b5d21f3dc8776c26f0356e615ef808dd2b8409efd8a8de6c5bc9851055939b3d0335ac62991fb38587e0c33c526bb7869c6fc9ae8336f85b06abf336c324e16832d64695fd7e11be2207bf9aed6f05698450f6871ee52b44b6ebc6b2a961a62bffe2176c7c73b90413dad35f87d5eaefa81bdbc81c8756fd787ab865b47c134299840,
    0x9ab5424e957dc9979a9bec72b32e7d011f8fa48cbafc05518f0613c256de4dc846a61326551150c8bb40ac344e79b0be8fd89b6985bc36e21dc8be686c8851fb397e44412bec28b7e7715b915dd85d0ab51d4a57bcaa371ffb49d94a09685069a92c84158c00d73d9c3d80c1431081baf03b69f3993fe778e3a3a6efd264b8e5247621d94c7133f55cc704d72ff34e8772d9093c7cb31bc5fd65cff077fa2e518bea7f789,
    0x230e0c6d672120d29704c84c926b0bcc167637afb2bababed81f41b9cacce77616e7a3ad5e9b407cf26e8bcb0a3aa57a01eadfacea6b8aa4ca74acb2e6be5abb6fd253a75e8d327f4d57e38da] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch193:TileBundle
    (Certified 90 99 (cell 830054410241024))
    (Certified 90 99 (cell 980066410241024))
    (Certified 90 99 (cell 1280078405120000))
    (Certified 90 99 (cell 1280078410241024)) :=
  ⟨curved gateData202.1 gateData202.2 [0x285bc27eb28513a3f01f68ec015048cd7b5235ff87bf704b0c6f7a8daac2eab7a3da62a60d5c43d9469b11cb4cd05b3cbdf7e622694d293bdc9526c88940fb6f9abdb625074fb0edddbcb32867b32bbde866bf1228b26883669f7497db2cc7b201196edb1bcb10ecbd6df2d9e3711ca5da9b84fb07390f4038b6f7557f4fa202a37ffdedafc8b3950040601c2fd057324b1a7ae02c797bae83a1faed50eeaf8a38d23a82fe73e66adddcfe089b99c24763c5dcdf3db021d28fdf79f26a03f5dc74013aa77c7efbc6,
    0x91a08f20432c4e0333cc99706dac296bdc9a15c82b1ff88f4a547d4a03439d7eb05b29634cb321c07c7f2321257504e5d617879669aedb1936f487e66fcbddbfb7cffc5aebe8f809ce9987db2e6f653008af6c200955124d9717f17e4e547341017df3cdd28141d6d9cafd74edc1b973ec98766b65e6001008819c7d8c84dbc4788b8856e2f54b203346d665e478f798b777886aaac467cc68010ffb60f09686dcfe4396147533d34461681e3b508f957c87ee00fa0,
    0x48e2192c8152508a6e12adba025a7373469971152c529a5b00d6cbdf574ef3d2d40972b643a98fba56ca555135d85fa592194f0c559772ad0ed0029257f93ec77e45d3b7e6a36c41c790a6e9cb4b5eb42bafaf98c9b02329aa9306800561c280e27460798ac51911e3e1a523801bd3596a962e00b4e1f47db349b4921bcd8dd6810990a6d8ecc75f0dd02dcb1ceabe8a3991323accc0b682795d59683da075bb026f3ad69dd3ba4a358d8a77e,
    0x19585fbe45b7a870fd544285b2ff40299ae4fdbab9914fd44f88c3151a34b2aed2acf1d4e59190b2ebda7675c37d451ae970c265b06f6a1c3de7309e5b19fc7c5ce32813bd2d010714af15e1fa585945d675223131bb844ed17d000abe77bab517f480395f4e2ebb66c179f308748e8ed4da4bb328bf1f9a6a162f898c0c216f35ceb2642f76349c873c71a8da91] (by decide +kernel),
   curved gateData203.1 gateData203.2 [0x471da5a0cdfff23db4ebe2510c8c457d4d40ef4cb805c0ced167c23c885057ca8746ef3b97fcc2c3dad396c485ac0db2fd0075025c4d087b3591db1435c2e98979e78c6a3d74bd3fe96701102381bdc928676085259af0ba753974914b98f3727d184f3f0842259c6d09f5746d1e6db3e70d4cb748a9acb7e03d0c2f02dcce6117ce4c079c1704655df1915c12600fde9f24db1fe79d023afc2441c3e9bb9b10cfafa123b5295ca778b63e4de,
    0x112b48bab32e7b2fe57b2e4e8936a629afc2ec04fae848db62a3cc1f3cf361e4757d15cac8526dd6d42cd3d16535a81fe5d943bf5698dc440a0539f0061295ea4168bc4d9ee8c6e8ce576ee86530a6e8375df15e4c9b0ae37f2e221005be9ef32c516a2be5edb165c9c272f3f8507a3a24e65f1d7f6b89502ec872621886a6c35cea4fe2de38c6b57d5] (by decide +kernel),
   curved gateData204.1 gateData204.2 [0x2d07feb5cb4c5b50ca0e8649d17b1245f420dfdeff46683d97035aa7be117c8f700d3e3d19c2a1f5d9a30207f9fad4f7f231450e497ecc138b7a1bfde59fab39371a20c509726b30d6f543c4551bde3e91a02e91eada23f6471187f7d49214245631c2b0643bdc7da88814aeac130abf660f662df9a8b6e7b750efd7ab7b562427a62f0636607b5f73148581dbf50a3c9ce7d7c89c7c2a1970cb460daa747a7bc2c51376d77e1015e69e2621bdccf8efe0935c587cc6b5ec60a47e52d7f2a44544a7688f43c381d8,
    0xa2a8d64807f1d074e7ca1ee87d6a0a19848b2afc8c5faee698e73fd55bdf2d2450e73f723e3f92bfdd6ada65fd9f040abc5cae935bc168ae0a644f7b0bd0dd05cc7c081eb12db256b2cc127a6b3be52bc1d7cc48338ac302c2abd0c2c1928cd2e5b16ba47949abb55603477a7e748204018f698e7fa5946868f4cf17136ee116d89bf64daac821d6b4f72d53265b03268cca64e617514972a9e6bd666bc2adc72b14f3263] (by decide +kernel),
   curved gateData204.1 gateData204.2 [0x454ad3ed062bfab766ec0f2206d936c9eaa90f3d7235556494c3ff3d5cbe1294e1b581f60b04022897d51579e4538091a7f1bc3f18202831f6c98446fbde9ae6134fc3e275bc94fcd656d2543a3081cc9d7119b95f59dda383bcafda0627c93d1f709aaf4de9d1ffb48d639e7d5f98dbde2b6d2517f6cd0cd085de3f305be152f6a78025f6ec0562b367f821f3fe559ffcf6f7d80d23e2b5500e177458561b78c230775a44619bb66f491a4a4,
    0x17d14691255a6e33c1d037644b543067b8f771c6db0bd278a578111eb0abfad7cf9e5fb7b05c71044d200e1c91c19261d7ceadb0af800563c91a76fd914654207d0c7a2be9bfa827a6208a3f1828201e3e06bedd6f15e598066c39a4b66b8b9e4cc354c7f6e7ea8015fb36b6121112afe59a922c9e1856312a6bd5925b1d40f9eb323b6d99a086ca1d8818a44b61] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch194:TileBundle
    (Certified 90 99 (cell 980054420482048))
    (Certified 90 99 (cell 1280078420482048))
    (Certified 90 99 (cell 1640102410240000))
    (Certified 90 99 (cell 2000131210240000)) :=
  ⟨curved gateData203.1 gateData203.2 [0x1b78e517f458195448be42a4ba1665848a68d15a5d0072896b92a295e550a2f6a206d9a77c5b6ebdab92466e90bad223802763ec294a9d7b2ac89c95b8c0e1fe24f3b4484ac0c09e300d6bd35bd098f64e3526c85212958a62424593bfffd600bbd82dec2afba69b1477aec1da740f23dd305b0ae906bfb62f2681d558af560eb67b4da2571b94b0ddb2b4391c49481035b87,
    0x894f6149474cb88e30a92e268b8664aca7d8460434af6ceff417a59bbaea6ed70e01abddcd3fbbd667d87be2] (by decide +kernel),
   curved gateData204.1 gateData204.2 [0x4d218056ddcca68b12b129bf81b3d8fe51ce233cc6f5d53250b8b7264d972af36484d4145cf96f5168cfe41ec09e888c2d5f57f0e932c6a19ec5de76767edf205ab56db2e5916423a86bc1abd480eed81ae2aef38b9d732b1f99b417887fb7f481ea50c20a260d1ee23e3315548185f93e4fa5cde4d6af105fb3e0b] (by decide +kernel),
   curved 0x237ad7a2c65ec3fa74a92922196f5c2364378ade89a988ddbc4cf201345a7e295b8460d62e93ffde7e4e65332a2f765afa45c84b847292b91ca2454a0a454 0xfc1d6b9f5a2d394296d24a2ba [0x20ad81b4b68be584ed451bf64a297e693d5da1c24874f7727db90dfd9c905afe7d2dcf024644a8e6f483861d5966800e74ced2e76a59c1856b48e924f790038f4b3c9145c095a243fa9e11b45fe1fb0b30d66f361205beefe3e6ed4734f7d4b8688e06711d24d94c0732a87b26d3b37c329564e976401e1bcf695f9f939d6bfbe5ee92ce906d6e1bda060c4f1ae71896e32ac5860d20f1714d6aa5e79ef46ef85b68574,
    0x11cfcd50d518106df2fb5022b9ee132db34772a01636e35f948a4297b523c10fcf98b4e627c09b6950bf881e87b075afa27aa8fe823f485695247b20e6219c30c9028aea15c014312b15a045932a7097989e7033a6b9113dfeee6efdd3dc8501c81cae098ab5fddb9d8ad2969a599c7875a30b08f6c355dde88132ff2ff751da209b1f5f5c7c333acb7] (by decide +kernel),
   curved gateData205.1 gateData205.2 [0x7a6e31ca22a0d679628a206a7e3f4ae66b57866d88dc2fa8e4df7fa8468fdaaa68870a0da0a8ac005fc9f25c9eb0cd05cbc735aa6a34cd3386f31b4344a3ca57615fa9971f2d60ce5e455ba4dc053530b0aa706803080852dd75a0303a40216aa1dc8ef0f1f4b11cfbb65789f3739b74ae834b6675b2c96ba48972cb65d3c35d] (by decide +kernel)⟩

set_option maxRecDepth 12288 in
set_option maxHeartbeats 32000000 in
noncomputable def batch195:TileBundle
    (Certified 90 99 (cell 2000102420482048))
    (Certified 90 99 (cell 2500160020480000))
    (Certified 90 99 (cell 3000200020480000))
    (Certified 90 99 (cell 3840240020480000)) :=
  ⟨curved gateData205.1 gateData205.2 [0x1b9bbaa821ae5adeb3c2021b2ec4c8f219bd7efc5179d83afe6de2227c304608f7a226d4170813aab0d97516692df1a0ec16a155aa1e1c91e3c9789e2a3cf975802dcd18ad3e8b5197541ce839dcb99f1fab99aad0f1dadf55dcb18d6abbddb3146b9d7a54281c904edd13130d9f3920d35567e28c67bdbf1347f1e330f59f07536c533636f9a12206aab1432150fe8b278f3] (by decide +kernel),
   curved 0x25cff4fa4875eb7f13c601b3e80e4f7fc3664f69b83ba1b56649e37cde087608d56870c1c83b290a1c00b5229ff84cc90a3d0655a47c19ec89a4706122d25 0x10deb5b1b5c411fb62a2abd631 [0x1a3868fcefbc9f3d66519b860fe1df2d31653e984ec4d4c45c42d312c9b0259d59768bdcb199ccb56ac452ace7bde50b91e4863cde7144a067b1e60f6888f6a02806e712d9ff7aae4918c12b85003b1b5ce9a87901b9d4b9b749b0a9e61b517b21a2b98638e36a4283b517dc216bf1028c629f4c4640500c83ffc6b5a083194d686976fa7d6e80c5f6d0c022f0ef51706f849,
    0x16afcad6ad95b691abd7c4fd843d87b8d792f284c98801450a9248e940ca45955a5bb17224a05f98476fa67eca5c1757644bba0aeade2d241ac72da101abfe2353815e44149d041e1bb3fadd789e62c75ab6fa2e5fbb993ba1f8ad82bd284a2d705c08620f7bd1a2b644173896d7] (by decide +kernel),
   curved 0x275e8fa61e3a3fa07421a6454d6202d4ec4e353cd8e2bb2b4ee63dab280ba14cf1138715a4fccccc8789fcb16577d47f2227140bff0e7e080d284332d81f5 0x119e8f149168fc778f9a6a5e40 [0x183d8c14961470a294216c7e6bf9a88094145311d2583ef0567f1be75a00a6616908922cfedb1ea1c8ac749ef79e0d0cea3deb0b3e2b47bb55175091947cf997439c09606a49175f137] (by decide +kernel),
   curved 0x2b479d98d89055d6cb9d338a76e832f1b8b321f5db6b8db5404c0d334b86d8ffc7b81e1286df6e0cdbc3692e5ae2a214df467ab650c79437a378135332eca 0x131317c1fadf58b33d06f139ed [0x514b1ce8098de21aed37e8834a76e2d9a5d0925e274b77193e3d8aff7063a1d389196287a8fc644eca2fc8631bfe77f4cea139bd7a428fda71233497094fef9efce73ebc602a966cd3b0cfe1d521c90e91205bf75aeb3773c1da659] (by decide +kernel)⟩



end Tang.CurveData
end

section
/- # Assembling the compact finite-degree witnesses -/

namespace Tang.CurveData
open Tang.Domain


open Tang.Pass

noncomputable def agrees (A B : Tile) :=
  decide (A.h = B.h) && decide (A.H = B.H) &&
  decide (A.q = B.q) && decide (A.Q = B.Q)

theorem comparison {A B : Tile} (h : agrees A B = true) : A = B := by
  cases A
  cases B
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl,rfl⟩,rfl⟩,rfl⟩ := h
  rfl

theorem sliceR {e N : ℕ} {A B C : Tile} (v : ℕ)
    (l : Certified e N A) (r : Certified e N C)
    (t : (agrees A {B with H := v} && agrees C {B with h := v}) = true) :
    Certified e N B := by
  rw [Bool.and_eq_true] at t
  obtain ⟨x,y⟩ := t
  apply cutReal v
  · rw [← comparison x]
    exact l
  · rw [← comparison y]
    exact r

theorem sliceA {e N : ℕ} {A B C : Tile} (v : ℕ)
    (l : Certified e N A) (r : Certified e N C)
    (t : (agrees A {B with Q := v} && agrees C {B with q := v}) = true) :
    Certified e N B := by
  rw [Bool.and_eq_true] at t
  obtain ⟨x,y⟩ := t
  apply cutAngle v
  · rw [← comparison x]
    exact l
  · rw [← comparison y]
    exact r

lemma c0 : Certified 8 9 (cell 312500010000) :=
  sliceR (reGrid 1) batch0.a batch0.b (by decide +kernel)

lemma c1 : Certified 8 9 (cell 625000010000) :=
  sliceA (angGrid 1) c0 batch0.c (by decide +kernel)

lemma c2 : Certified 8 9 (cell 625000020000) :=
  sliceR (reGrid 2) c1 batch0.d (by decide +kernel)

lemma c3 : Certified 8 9 (cell 1250000020000) :=
  sliceA (angGrid 2) c2 batch1.a (by decide +kernel)

lemma c4 : Certified 8 9 (cell 1250000040000) :=
  sliceR (reGrid 4) c3 batch1.b (by decide +kernel)

lemma c5 : Certified 8 9 (cell 2500000040000) :=
  sliceA (angGrid 4) c4 batch1.c (by decide +kernel)

lemma c6 : Certified 8 9 (cell 2500000080000) :=
  sliceR (reGrid 8) c5 batch1.d (by decide +kernel)

lemma c7 : Certified 8 9 (cell 5000000080000) :=
  sliceA (angGrid 8) c6 batch2.a (by decide +kernel)

lemma c8 : Certified 8 9 (cell 5000000160000) :=
  sliceR (reGrid 16) c7 batch2.b (by decide +kernel)

lemma c9 : Certified 8 9 (cell 10000000160000) :=
  sliceA (angGrid 16) c8 batch2.c (by decide +kernel)

lemma c10 : Certified 8 9 (cell 10000000320000) :=
  sliceR (reGrid 32) c9 batch2.d (by decide +kernel)

lemma c11 : Certified 8 9 (cell 20000800320000) :=
  sliceR (reGrid 32) batch3.a batch3.b (by decide +kernel)

lemma c12 : Certified 8 9 (cell 20000000320000) :=
  sliceA (angGrid 32) c10 c11 (by decide +kernel)

lemma c13 : Certified 8 9 (cell 10000000640064) :=
  sliceR (reGrid 96) batch3.c batch3.d (by decide +kernel)

lemma c14 : Certified 8 9 (cell 20000000640064) :=
  sliceA (angGrid 32) c13 batch4.a (by decide +kernel)

lemma c15 : Certified 8 9 (cell 20000000640000) :=
  sliceR (reGrid 64) c12 c14 (by decide +kernel)

lemma c16 : Certified 8 9 (cell 40001600640000) :=
  sliceR (reGrid 64) batch4.b batch4.c (by decide +kernel)

lemma c17 : Certified 8 9 (cell 40000000640000) :=
  sliceA (angGrid 64) c15 c16 (by decide +kernel)

lemma c18 : Certified 8 9 (cell 10000000960128) :=
  sliceR (reGrid 160) batch4.d batch5.a (by decide +kernel)

lemma c19 : Certified 8 9 (cell 20000000960128) :=
  sliceA (angGrid 32) c18 batch5.b (by decide +kernel)

lemma c20 : Certified 8 9 (cell 10000001280192) :=
  sliceR (reGrid 224) batch5.c batch5.d (by decide +kernel)

lemma c21 : Certified 8 9 (cell 20000801280192) :=
  sliceR (reGrid 224) batch6.a batch6.b (by decide +kernel)

lemma c22 : Certified 8 9 (cell 20000001280192) :=
  sliceA (angGrid 32) c20 c21 (by decide +kernel)

lemma c23 : Certified 8 9 (cell 20000001280128) :=
  sliceR (reGrid 192) c19 c22 (by decide +kernel)

lemma c24 : Certified 8 9 (cell 40001601280192) :=
  sliceA (angGrid 96) batch6.d batch7.a (by decide +kernel)

lemma c25 : Certified 8 9 (cell 40001601280128) :=
  sliceR (reGrid 192) batch6.c c24 (by decide +kernel)

lemma c26 : Certified 8 9 (cell 40000001280128) :=
  sliceA (angGrid 64) c23 c25 (by decide +kernel)

lemma c27 : Certified 8 9 (cell 40000001280000) :=
  sliceR (reGrid 128) c17 c26 (by decide +kernel)

lemma c28 : Certified 8 9 (cell 10000001600256) :=
  sliceR (reGrid 288) batch7.b batch7.c (by decide +kernel)

lemma c29 : Certified 8 9 (cell 20000801600256) :=
  sliceR (reGrid 288) batch7.d batch8.a (by decide +kernel)

lemma c30 : Certified 8 9 (cell 20000001600256) :=
  sliceA (angGrid 32) c28 c29 (by decide +kernel)

lemma c31 : Certified 8 9 (cell 10000001920320) :=
  sliceR (reGrid 352) batch8.b batch8.c (by decide +kernel)

lemma c32 : Certified 8 9 (cell 20000801920320) :=
  sliceR (reGrid 352) batch8.d batch9.a (by decide +kernel)

lemma c33 : Certified 8 9 (cell 20000001920320) :=
  sliceA (angGrid 32) c31 c32 (by decide +kernel)

lemma c34 : Certified 8 9 (cell 20000001920256) :=
  sliceR (reGrid 320) c30 c33 (by decide +kernel)

lemma c35 : Certified 8 9 (cell 40001601600256) :=
  sliceA (angGrid 96) batch9.b batch9.c (by decide +kernel)

lemma c36 : Certified 8 9 (cell 30001601920320) :=
  sliceR (reGrid 352) batch9.d batch10.a (by decide +kernel)

lemma c37 : Certified 8 9 (cell 40001601920320) :=
  sliceA (angGrid 96) c36 batch10.b (by decide +kernel)

lemma c38 : Certified 8 9 (cell 40001601920256) :=
  sliceR (reGrid 320) c35 c37 (by decide +kernel)

lemma c39 : Certified 8 9 (cell 40000001920256) :=
  sliceA (angGrid 64) c34 c38 (by decide +kernel)

lemma c40 : Certified 8 9 (cell 10000002240384) :=
  sliceR (reGrid 416) batch10.c batch10.d (by decide +kernel)

lemma c41 : Certified 8 9 (cell 20000802240384) :=
  sliceR (reGrid 416) batch11.a batch11.b (by decide +kernel)

lemma c42 : Certified 8 9 (cell 20000002240384) :=
  sliceA (angGrid 32) c40 c41 (by decide +kernel)

lemma c43 : Certified 8 9 (cell 10000002560448) :=
  sliceR (reGrid 480) batch11.c batch11.d (by decide +kernel)

lemma c44 : Certified 8 9 (cell 20000802560448) :=
  sliceR (reGrid 480) batch12.a batch12.b (by decide +kernel)

lemma c45 : Certified 8 9 (cell 20000002560448) :=
  sliceA (angGrid 32) c43 c44 (by decide +kernel)

lemma c46 : Certified 8 9 (cell 20000002560384) :=
  sliceR (reGrid 448) c42 c45 (by decide +kernel)

lemma c47 : Certified 8 9 (cell 30001602240384) :=
  sliceR (reGrid 416) batch12.c batch12.d (by decide +kernel)

lemma c48 : Certified 8 9 (cell 40002402240384) :=
  sliceR (reGrid 416) batch13.a batch13.b (by decide +kernel)

lemma c49 : Certified 8 9 (cell 40001602240384) :=
  sliceA (angGrid 96) c47 c48 (by decide +kernel)

lemma c50 : Certified 8 9 (cell 30001602560448) :=
  sliceR (reGrid 480) batch13.c batch13.d (by decide +kernel)

lemma c51 : Certified 8 9 (cell 40002402560448) :=
  sliceR (reGrid 480) batch14.a batch14.b (by decide +kernel)

lemma c52 : Certified 8 9 (cell 40001602560448) :=
  sliceA (angGrid 96) c50 c51 (by decide +kernel)

lemma c53 : Certified 8 9 (cell 40001602560384) :=
  sliceR (reGrid 448) c49 c52 (by decide +kernel)

lemma c54 : Certified 8 9 (cell 40000002560384) :=
  sliceA (angGrid 64) c46 c53 (by decide +kernel)

lemma c55 : Certified 8 9 (cell 40000002560256) :=
  sliceR (reGrid 384) c39 c54 (by decide +kernel)

lemma c56 : Certified 8 9 (cell 40000002560000) :=
  sliceR (reGrid 256) c27 c55 (by decide +kernel)

lemma c57 : Certified 8 9 (cell 10000002880512) :=
  sliceR (reGrid 544) batch14.c batch14.d (by decide +kernel)

lemma c58 : Certified 8 9 (cell 20000802880512) :=
  sliceR (reGrid 544) batch15.a batch15.b (by decide +kernel)

lemma c59 : Certified 8 9 (cell 20000002880512) :=
  sliceA (angGrid 32) c57 c58 (by decide +kernel)

lemma c60 : Certified 8 9 (cell 10000003200576) :=
  sliceR (reGrid 608) batch15.c batch15.d (by decide +kernel)

lemma c61 : Certified 8 9 (cell 20000803200576) :=
  sliceR (reGrid 608) batch16.a batch16.b (by decide +kernel)

lemma c62 : Certified 8 9 (cell 20000003200576) :=
  sliceA (angGrid 32) c60 c61 (by decide +kernel)

lemma c63 : Certified 8 9 (cell 20000003200512) :=
  sliceR (reGrid 576) c59 c62 (by decide +kernel)

lemma c64 : Certified 8 9 (cell 30001602880512) :=
  sliceR (reGrid 544) batch16.c batch16.d (by decide +kernel)

lemma c65 : Certified 8 9 (cell 40002402880512) :=
  sliceR (reGrid 544) batch17.a batch17.b (by decide +kernel)

lemma c66 : Certified 8 9 (cell 40001602880512) :=
  sliceA (angGrid 96) c64 c65 (by decide +kernel)

lemma c67 : Certified 8 9 (cell 30001603200576) :=
  sliceR (reGrid 608) batch17.c batch17.d (by decide +kernel)

lemma c68 : Certified 8 9 (cell 40002403200576) :=
  sliceR (reGrid 608) batch18.a batch18.b (by decide +kernel)

lemma c69 : Certified 8 9 (cell 40001603200576) :=
  sliceA (angGrid 96) c67 c68 (by decide +kernel)

lemma c70 : Certified 8 9 (cell 40001603200512) :=
  sliceR (reGrid 576) c66 c69 (by decide +kernel)

lemma c71 : Certified 8 9 (cell 40000003200512) :=
  sliceA (angGrid 64) c63 c70 (by decide +kernel)

lemma c72 : Certified 8 9 (cell 20000803520640) :=
  sliceR (reGrid 672) batch18.d batch19.a (by decide +kernel)

lemma c73 : Certified 8 9 (cell 20000003520640) :=
  sliceA (angGrid 32) batch18.c c72 (by decide +kernel)

lemma c74 : Certified 8 9 (cell 20000003840704) :=
  sliceA (angGrid 32) batch19.b batch19.c (by decide +kernel)

lemma c75 : Certified 8 9 (cell 20000003840640) :=
  sliceR (reGrid 704) c73 c74 (by decide +kernel)

lemma c76 : Certified 8 9 (cell 30001603520640) :=
  sliceR (reGrid 672) batch19.d batch20.a (by decide +kernel)

lemma c77 : Certified 8 9 (cell 40001603520640) :=
  sliceA (angGrid 96) c76 batch20.b (by decide +kernel)

lemma c78 : Certified 8 9 (cell 40001603840704) :=
  sliceA (angGrid 96) batch20.c batch20.d (by decide +kernel)

lemma c79 : Certified 8 9 (cell 40001603840640) :=
  sliceR (reGrid 704) c77 c78 (by decide +kernel)

lemma c80 : Certified 8 9 (cell 40000003840640) :=
  sliceA (angGrid 64) c75 c79 (by decide +kernel)

lemma c81 : Certified 8 9 (cell 40000003840512) :=
  sliceR (reGrid 640) c71 c80 (by decide +kernel)

lemma c82 : Certified 8 9 (cell 20000004160768) :=
  sliceA (angGrid 32) batch21.a batch21.b (by decide +kernel)

lemma c83 : Certified 8 9 (cell 20000004480768) :=
  sliceR (reGrid 832) c82 batch21.c (by decide +kernel)

lemma c84 : Certified 8 9 (cell 40001604160768) :=
  sliceA (angGrid 96) batch21.d batch22.a (by decide +kernel)

lemma c85 : Certified 8 9 (cell 40001604480768) :=
  sliceR (reGrid 832) c84 batch22.b (by decide +kernel)

lemma c86 : Certified 8 9 (cell 40000004480768) :=
  sliceA (angGrid 64) c83 c85 (by decide +kernel)

lemma c87 : Certified 8 9 (cell 40000005120896) :=
  sliceA (angGrid 64) batch22.c batch22.d (by decide +kernel)

lemma c88 : Certified 8 9 (cell 40000005120768) :=
  sliceR (reGrid 896) c86 c87 (by decide +kernel)

lemma c89 : Certified 8 9 (cell 40000005120512) :=
  sliceR (reGrid 768) c81 c88 (by decide +kernel)

lemma c90 : Certified 8 9 (cell 40000005120000) :=
  sliceR (reGrid 512) c56 c89 (by decide +kernel)

lemma c91 : Certified 8 9 (cell 40000006401024) :=
  sliceR (reGrid 1152) batch23.a batch23.b (by decide +kernel)

lemma c92 : Certified 8 9 (cell 40000007681024) :=
  sliceR (reGrid 1280) c91 batch23.c (by decide +kernel)

lemma c93 : Certified 8 9 (cell 40000010241024) :=
  sliceR (reGrid 1536) c92 batch23.d (by decide +kernel)

lemma c94 : Certified 8 9 (cell 40000010240000) :=
  sliceR (reGrid 1024) c90 c93 (by decide +kernel)

lemma c95 : Certified 8 9 (cell 40000020480000) :=
  sliceR (reGrid 2048) c94 batch24.a (by decide +kernel)

lemma c96 : Certified 8 9 (cell 55003201280128) :=
  sliceR (reGrid 192) batch24.c batch24.d (by decide +kernel)

lemma c97 : Certified 8 9 (cell 70003201280128) :=
  sliceA (angGrid 176) c96 batch25.a (by decide +kernel)

lemma c98 : Certified 8 9 (cell 70003201280000) :=
  sliceR (reGrid 128) batch24.b c97 (by decide +kernel)

lemma c99 : Certified 8 9 (cell 100005601280000) :=
  sliceR (reGrid 128) batch25.b batch25.c (by decide +kernel)

lemma c100 : Certified 8 9 (cell 100003201280000) :=
  sliceA (angGrid 224) c98 c99 (by decide +kernel)

lemma c101 : Certified 8 9 (cell 55003201920256) :=
  sliceR (reGrid 320) batch25.d batch26.a (by decide +kernel)

lemma c102 : Certified 8 9 (cell 70004401920256) :=
  sliceR (reGrid 320) batch26.b batch26.c (by decide +kernel)

lemma c103 : Certified 8 9 (cell 70003201920256) :=
  sliceA (angGrid 176) c101 c102 (by decide +kernel)

lemma c104 : Certified 8 9 (cell 55003202560448) :=
  sliceA (angGrid 152) batch27.a batch27.b (by decide +kernel)

lemma c105 : Certified 8 9 (cell 55003202560384) :=
  sliceR (reGrid 448) batch26.d c104 (by decide +kernel)

lemma c106 : Certified 8 9 (cell 70004402560384) :=
  sliceR (reGrid 448) batch27.c batch27.d (by decide +kernel)

lemma c107 : Certified 8 9 (cell 70003202560384) :=
  sliceA (angGrid 176) c105 c106 (by decide +kernel)

lemma c108 : Certified 8 9 (cell 70003202560256) :=
  sliceR (reGrid 384) c103 c107 (by decide +kernel)

lemma c109 : Certified 8 9 (cell 100005602560384) :=
  sliceA (angGrid 272) batch28.b batch28.c (by decide +kernel)

lemma c110 : Certified 8 9 (cell 100005602560256) :=
  sliceR (reGrid 384) batch28.a c109 (by decide +kernel)

lemma c111 : Certified 8 9 (cell 100003202560256) :=
  sliceA (angGrid 224) c108 c110 (by decide +kernel)

lemma c112 : Certified 8 9 (cell 100003202560000) :=
  sliceR (reGrid 256) c100 c111 (by decide +kernel)

lemma c113 : Certified 8 9 (cell 160008001280000) :=
  sliceA (angGrid 416) batch28.d batch29.a (by decide +kernel)

lemma c114 : Certified 8 9 (cell 130008002560256) :=
  sliceR (reGrid 384) batch29.b batch29.c (by decide +kernel)

lemma c115 : Certified 8 9 (cell 160008002560256) :=
  sliceA (angGrid 416) c114 batch29.d (by decide +kernel)

lemma c116 : Certified 8 9 (cell 160008002560000) :=
  sliceR (reGrid 256) c113 c115 (by decide +kernel)

lemma c117 : Certified 8 9 (cell 160003202560000) :=
  sliceA (angGrid 320) c112 c116 (by decide +kernel)

lemma c118 : Certified 8 9 (cell 55003202880512) :=
  sliceA (angGrid 152) batch30.a batch30.b (by decide +kernel)

lemma c119 : Certified 8 9 (cell 55003203200576) :=
  sliceA (angGrid 152) batch30.c batch30.d (by decide +kernel)

lemma c120 : Certified 8 9 (cell 55003203200512) :=
  sliceR (reGrid 576) c118 c119 (by decide +kernel)

lemma c121 : Certified 8 9 (cell 70004403200512) :=
  sliceR (reGrid 576) batch31.a batch31.b (by decide +kernel)

lemma c122 : Certified 8 9 (cell 70003203200512) :=
  sliceA (angGrid 176) c120 c121 (by decide +kernel)

lemma c123 : Certified 8 9 (cell 55003203840640) :=
  sliceR (reGrid 704) batch31.c batch31.d (by decide +kernel)

lemma c124 : Certified 8 9 (cell 70004403840640) :=
  sliceR (reGrid 704) batch32.a batch32.b (by decide +kernel)

lemma c125 : Certified 8 9 (cell 70003203840640) :=
  sliceA (angGrid 176) c123 c124 (by decide +kernel)

lemma c126 : Certified 8 9 (cell 70003203840512) :=
  sliceR (reGrid 640) c122 c125 (by decide +kernel)

lemma c127 : Certified 8 9 (cell 100005603200512) :=
  sliceA (angGrid 272) batch32.c batch32.d (by decide +kernel)

lemma c128 : Certified 8 9 (cell 100005603840640) :=
  sliceA (angGrid 272) batch33.a batch33.b (by decide +kernel)

lemma c129 : Certified 8 9 (cell 100005603840512) :=
  sliceR (reGrid 640) c127 c128 (by decide +kernel)

lemma c130 : Certified 8 9 (cell 100003203840512) :=
  sliceA (angGrid 224) c126 c129 (by decide +kernel)

lemma c131 : Certified 8 9 (cell 70003204480768) :=
  sliceA (angGrid 176) batch33.c batch33.d (by decide +kernel)

lemma c132 : Certified 8 9 (cell 70003205120768) :=
  sliceR (reGrid 896) c131 batch34.a (by decide +kernel)

lemma c133 : Certified 8 9 (cell 100003205120768) :=
  sliceA (angGrid 224) c132 batch34.b (by decide +kernel)

lemma c134 : Certified 8 9 (cell 100003205120512) :=
  sliceR (reGrid 768) c130 c133 (by decide +kernel)

lemma c135 : Certified 8 9 (cell 160008003840512) :=
  sliceA (angGrid 416) batch34.c batch34.d (by decide +kernel)

lemma c136 : Certified 8 9 (cell 160008005120512) :=
  sliceR (reGrid 768) c135 batch35.a (by decide +kernel)

lemma c137 : Certified 8 9 (cell 160003205120512) :=
  sliceA (angGrid 320) c134 c136 (by decide +kernel)

lemma c138 : Certified 8 9 (cell 160003205120000) :=
  sliceR (reGrid 512) c117 c137 (by decide +kernel)

lemma c139 : Certified 8 9 (cell 100003207681024) :=
  sliceR (reGrid 1280) batch35.b batch35.c (by decide +kernel)

lemma c140 : Certified 8 9 (cell 160003207681024) :=
  sliceA (angGrid 320) c139 batch35.d (by decide +kernel)

lemma c141 : Certified 8 9 (cell 160003210241024) :=
  sliceR (reGrid 1536) c140 batch36.a (by decide +kernel)

lemma c142 : Certified 8 9 (cell 160003210240000) :=
  sliceR (reGrid 1024) c138 c141 (by decide +kernel)

lemma c143 : Certified 8 9 (cell 160003220480000) :=
  sliceR (reGrid 2048) c142 batch36.b (by decide +kernel)

lemma c144 : Certified 8 9 (cell 160000020480000) :=
  sliceA (angGrid 128) c95 c143 (by decide +kernel)

lemma c145 : Certified 8 9 (cell 280012802560000) :=
  sliceA (angGrid 704) batch36.c batch36.d (by decide +kernel)

lemma c146 : Certified 8 9 (cell 280012805120000) :=
  sliceR (reGrid 512) c145 batch37.a (by decide +kernel)

lemma c147 : Certified 8 9 (cell 400012805120000) :=
  sliceA (angGrid 896) c146 batch37.b (by decide +kernel)

lemma c148 : Certified 8 9 (cell 400012810241024) :=
  sliceA (angGrid 896) batch37.c batch37.d (by decide +kernel)

lemma c149 : Certified 8 9 (cell 400012810240000) :=
  sliceR (reGrid 1024) c147 c148 (by decide +kernel)

lemma c150 : Certified 8 9 (cell 400012820480000) :=
  sliceR (reGrid 2048) c149 batch38.a (by decide +kernel)

lemma c151 : Certified 8 9 (cell 720032010241024) :=
  sliceA (angGrid 1792) batch38.c batch38.d (by decide +kernel)

lemma c152 : Certified 8 9 (cell 720032010240000) :=
  sliceR (reGrid 1024) batch38.b c151 (by decide +kernel)

lemma c153 : Certified 8 9 (cell 720032020480000) :=
  sliceR (reGrid 2048) c152 batch39.a (by decide +kernel)

lemma c154 : Certified 8 9 (cell 720012820480000) :=
  sliceA (angGrid 1280) c150 c153 (by decide +kernel)

lemma c155 : Certified 8 9 (cell 720000020480000) :=
  sliceA (angGrid 512) c144 c154 (by decide +kernel)

lemma c156 : Certified 8 9 (cell 1280057620480000) :=
  sliceR (reGrid 2048) batch39.b batch39.c (by decide +kernel)

lemma c157 : Certified 8 9 (cell 2000057620480000) :=
  sliceA (angGrid 4096) c156 batch39.d (by decide +kernel)

lemma c158 : Certified 8 9 (cell 3840160020480000) :=
  sliceA (angGrid 9600) batch40.a batch40.b (by decide +kernel)

lemma c159 : Certified 8 9 (cell 3840057620480000) :=
  sliceA (angGrid 6400) c157 c158 (by decide +kernel)

lemma c160 : Certified 8 9 window :=
  sliceA (angGrid 2304) c155 c159 (by decide +kernel)

lemma c161 : Certified 10 11 (cell 625000020000) :=
  sliceR (reGrid 2) batch40.c batch40.d (by decide +kernel)

lemma c162 : Certified 10 11 (cell 1250000020000) :=
  sliceA (angGrid 2) c161 batch41.a (by decide +kernel)

lemma c163 : Certified 10 11 (cell 1250000040000) :=
  sliceR (reGrid 4) c162 batch41.b (by decide +kernel)

lemma c164 : Certified 10 11 (cell 2500000040000) :=
  sliceA (angGrid 4) c163 batch41.c (by decide +kernel)

lemma c165 : Certified 10 11 (cell 2500000080000) :=
  sliceR (reGrid 8) c164 batch41.d (by decide +kernel)

lemma c166 : Certified 10 11 (cell 5000000080000) :=
  sliceA (angGrid 8) c165 batch42.a (by decide +kernel)

lemma c167 : Certified 10 11 (cell 5000000160000) :=
  sliceR (reGrid 16) c166 batch42.b (by decide +kernel)

lemma c168 : Certified 10 11 (cell 10000000160000) :=
  sliceA (angGrid 16) c167 batch42.c (by decide +kernel)

lemma c169 : Certified 10 11 (cell 10000000320000) :=
  sliceR (reGrid 32) c168 batch42.d (by decide +kernel)

lemma c170 : Certified 10 11 (cell 20000000320000) :=
  sliceA (angGrid 32) c169 batch43.a (by decide +kernel)

lemma c171 : Certified 10 11 (cell 20000000640000) :=
  sliceR (reGrid 64) c170 batch43.b (by decide +kernel)

lemma c172 : Certified 10 11 (cell 40001600640000) :=
  sliceR (reGrid 64) batch43.c batch43.d (by decide +kernel)

lemma c173 : Certified 10 11 (cell 40000000640000) :=
  sliceA (angGrid 64) c171 c172 (by decide +kernel)

lemma c174 : Certified 10 11 (cell 20000001280128) :=
  sliceR (reGrid 192) batch44.a batch44.b (by decide +kernel)

lemma c175 : Certified 10 11 (cell 40000001280128) :=
  sliceA (angGrid 64) c174 batch44.c (by decide +kernel)

lemma c176 : Certified 10 11 (cell 40000001280000) :=
  sliceR (reGrid 128) c173 c175 (by decide +kernel)

lemma c177 : Certified 10 11 (cell 40000001920256) :=
  sliceA (angGrid 64) batch44.d batch45.a (by decide +kernel)

lemma c178 : Certified 10 11 (cell 40000002560256) :=
  sliceR (reGrid 384) c177 batch45.b (by decide +kernel)

lemma c179 : Certified 10 11 (cell 40000002560000) :=
  sliceR (reGrid 256) c176 c178 (by decide +kernel)

lemma c180 : Certified 10 11 (cell 40000005120512) :=
  sliceR (reGrid 768) batch45.c batch45.d (by decide +kernel)

lemma c181 : Certified 10 11 (cell 40000005120000) :=
  sliceR (reGrid 512) c179 c180 (by decide +kernel)

lemma c182 : Certified 10 11 (cell 40000010240000) :=
  sliceR (reGrid 1024) c181 batch46.a (by decide +kernel)

lemma c183 : Certified 10 11 (cell 40000020480000) :=
  sliceR (reGrid 2048) c182 batch46.b (by decide +kernel)

lemma c184 : Certified 10 11 (cell 70003201280000) :=
  sliceR (reGrid 128) batch46.c batch46.d (by decide +kernel)

lemma c185 : Certified 10 11 (cell 100003201280000) :=
  sliceA (angGrid 224) c184 batch47.a (by decide +kernel)

lemma c186 : Certified 10 11 (cell 70003202560256) :=
  sliceR (reGrid 384) batch47.b batch47.c (by decide +kernel)

lemma c187 : Certified 10 11 (cell 100003202560256) :=
  sliceA (angGrid 224) c186 batch47.d (by decide +kernel)

lemma c188 : Certified 10 11 (cell 100003202560000) :=
  sliceR (reGrid 256) c185 c187 (by decide +kernel)

lemma c189 : Certified 10 11 (cell 160008002560000) :=
  sliceR (reGrid 256) batch48.a batch48.b (by decide +kernel)

lemma c190 : Certified 10 11 (cell 160003202560000) :=
  sliceA (angGrid 320) c188 c189 (by decide +kernel)

lemma c191 : Certified 10 11 (cell 160003205120512) :=
  sliceA (angGrid 320) batch48.c batch48.d (by decide +kernel)

lemma c192 : Certified 10 11 (cell 160003205120000) :=
  sliceR (reGrid 512) c190 c191 (by decide +kernel)

lemma c193 : Certified 10 11 (cell 160003210240000) :=
  sliceR (reGrid 1024) c192 batch49.a (by decide +kernel)

lemma c194 : Certified 10 11 (cell 160003220480000) :=
  sliceR (reGrid 2048) c193 batch49.b (by decide +kernel)

lemma c195 : Certified 10 11 (cell 160000020480000) :=
  sliceA (angGrid 128) c183 c194 (by decide +kernel)

lemma c196 : Certified 10 11 (cell 280012805120000) :=
  sliceR (reGrid 512) batch49.c batch49.d (by decide +kernel)

lemma c197 : Certified 10 11 (cell 400012805120000) :=
  sliceA (angGrid 896) c196 batch50.a (by decide +kernel)

lemma c198 : Certified 10 11 (cell 400012810240000) :=
  sliceR (reGrid 1024) c197 batch50.b (by decide +kernel)

lemma c199 : Certified 10 11 (cell 400012820480000) :=
  sliceR (reGrid 2048) c198 batch50.c (by decide +kernel)

lemma c200 : Certified 10 11 (cell 720032010240000) :=
  sliceR (reGrid 1024) batch50.d batch51.a (by decide +kernel)

lemma c201 : Certified 10 11 (cell 720032020480000) :=
  sliceR (reGrid 2048) c200 batch51.b (by decide +kernel)

lemma c202 : Certified 10 11 (cell 720012820480000) :=
  sliceA (angGrid 1280) c199 c201 (by decide +kernel)

lemma c203 : Certified 10 11 (cell 720000020480000) :=
  sliceA (angGrid 512) c195 c202 (by decide +kernel)

lemma c204 : Certified 10 11 (cell 1280057620480000) :=
  sliceR (reGrid 2048) batch51.c batch51.d (by decide +kernel)

lemma c205 : Certified 10 11 (cell 2000057620480000) :=
  sliceA (angGrid 4096) c204 batch52.a (by decide +kernel)

lemma c206 : Certified 10 11 (cell 3840160020480000) :=
  sliceA (angGrid 9600) batch52.b batch52.c (by decide +kernel)

lemma c207 : Certified 10 11 (cell 3840057620480000) :=
  sliceA (angGrid 6400) c205 c206 (by decide +kernel)

lemma c208 : Certified 10 11 window :=
  sliceA (angGrid 2304) c203 c207 (by decide +kernel)

lemma c209 : Certified 12 13 (cell 1562500040000) :=
  sliceR (reGrid 4) batch52.d batch53.a (by decide +kernel)

lemma c210 : Certified 12 13 (cell 3125000040000) :=
  sliceA (angGrid 5) c209 batch53.b (by decide +kernel)

lemma c211 : Certified 12 13 (cell 3125000080000) :=
  sliceR (reGrid 8) c210 batch53.c (by decide +kernel)

lemma c212 : Certified 12 13 (cell 6250000080000) :=
  sliceA (angGrid 10) c211 batch53.d (by decide +kernel)

lemma c213 : Certified 12 13 (cell 6250000160000) :=
  sliceR (reGrid 16) c212 batch54.a (by decide +kernel)

lemma c214 : Certified 12 13 (cell 12500000160000) :=
  sliceA (angGrid 20) c213 batch54.b (by decide +kernel)

lemma c215 : Certified 12 13 (cell 12500000320000) :=
  sliceR (reGrid 32) c214 batch54.c (by decide +kernel)

lemma c216 : Certified 12 13 (cell 25000000320000) :=
  sliceA (angGrid 40) c215 batch54.d (by decide +kernel)

lemma c217 : Certified 12 13 (cell 25000000640000) :=
  sliceR (reGrid 64) c216 batch55.a (by decide +kernel)

lemma c218 : Certified 12 13 (cell 50000000640000) :=
  sliceA (angGrid 80) c217 batch55.b (by decide +kernel)

lemma c219 : Certified 12 13 (cell 50000001280000) :=
  sliceR (reGrid 128) c218 batch55.c (by decide +kernel)

lemma c220 : Certified 12 13 (cell 100004001280000) :=
  sliceR (reGrid 128) batch55.d batch56.a (by decide +kernel)

lemma c221 : Certified 12 13 (cell 100000001280000) :=
  sliceA (angGrid 160) c219 c220 (by decide +kernel)

lemma c222 : Certified 12 13 (cell 50000002560256) :=
  sliceR (reGrid 384) batch56.b batch56.c (by decide +kernel)

lemma c223 : Certified 12 13 (cell 100000002560256) :=
  sliceA (angGrid 160) c222 batch56.d (by decide +kernel)

lemma c224 : Certified 12 13 (cell 100000002560000) :=
  sliceR (reGrid 256) c221 c223 (by decide +kernel)

lemma c225 : Certified 12 13 (cell 100000005120000) :=
  sliceR (reGrid 512) c224 batch57.a (by decide +kernel)

lemma c226 : Certified 12 13 (cell 100000010240000) :=
  sliceR (reGrid 1024) c225 batch57.b (by decide +kernel)

lemma c227 : Certified 12 13 (cell 100000020480000) :=
  sliceR (reGrid 2048) c226 batch57.c (by decide +kernel)

lemma c228 : Certified 12 13 (cell 155008002560000) :=
  sliceR (reGrid 256) batch57.d batch58.a (by decide +kernel)

lemma c229 : Certified 12 13 (cell 210008002560000) :=
  sliceA (angGrid 496) c228 batch58.b (by decide +kernel)

lemma c230 : Certified 12 13 (cell 210008005120000) :=
  sliceR (reGrid 512) c229 batch58.c (by decide +kernel)

lemma c231 : Certified 12 13 (cell 320008005120000) :=
  sliceA (angGrid 672) c230 batch58.d (by decide +kernel)

lemma c232 : Certified 12 13 (cell 320008010240000) :=
  sliceR (reGrid 1024) c231 batch59.a (by decide +kernel)

lemma c233 : Certified 12 13 (cell 320008020480000) :=
  sliceR (reGrid 2048) c232 batch59.b (by decide +kernel)

lemma c234 : Certified 12 13 (cell 680025610240000) :=
  sliceR (reGrid 1024) batch59.c batch59.d (by decide +kernel)

lemma c235 : Certified 12 13 (cell 680025620480000) :=
  sliceR (reGrid 2048) c234 batch60.a (by decide +kernel)

lemma c236 : Certified 12 13 (cell 680008020480000) :=
  sliceA (angGrid 1024) c233 c235 (by decide +kernel)

lemma c237 : Certified 12 13 (cell 680000020480000) :=
  sliceA (angGrid 320) c227 c236 (by decide +kernel)

lemma c238 : Certified 12 13 (cell 1280054420480000) :=
  sliceR (reGrid 2048) batch60.b batch60.c (by decide +kernel)

lemma c239 : Certified 12 13 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c238 batch60.d (by decide +kernel)

lemma c240 : Certified 12 13 (cell 3840160020480000) :=
  sliceA (angGrid 9600) batch61.a batch61.b (by decide +kernel)

lemma c241 : Certified 12 13 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c239 c240 (by decide +kernel)

lemma c242 : Certified 12 13 window :=
  sliceA (angGrid 2176) c237 c241 (by decide +kernel)

lemma c243 : Certified 14 16 (cell 1562500040000) :=
  sliceR (reGrid 4) batch61.c batch61.d (by decide +kernel)

lemma c244 : Certified 14 16 (cell 3125000040000) :=
  sliceA (angGrid 5) c243 batch62.a (by decide +kernel)

lemma c245 : Certified 14 16 (cell 3125000080000) :=
  sliceR (reGrid 8) c244 batch62.b (by decide +kernel)

lemma c246 : Certified 14 16 (cell 6250000080000) :=
  sliceA (angGrid 10) c245 batch62.c (by decide +kernel)

lemma c247 : Certified 14 16 (cell 6250000160000) :=
  sliceR (reGrid 16) c246 batch62.d (by decide +kernel)

lemma c248 : Certified 14 16 (cell 12500000160000) :=
  sliceA (angGrid 20) c247 batch63.a (by decide +kernel)

lemma c249 : Certified 14 16 (cell 12500000320000) :=
  sliceR (reGrid 32) c248 batch63.b (by decide +kernel)

lemma c250 : Certified 14 16 (cell 25000000320000) :=
  sliceA (angGrid 40) c249 batch63.c (by decide +kernel)

lemma c251 : Certified 14 16 (cell 25000000640000) :=
  sliceR (reGrid 64) c250 batch63.d (by decide +kernel)

lemma c252 : Certified 14 16 (cell 50000000640000) :=
  sliceA (angGrid 80) c251 batch64.a (by decide +kernel)

lemma c253 : Certified 14 16 (cell 50000001280128) :=
  sliceA (angGrid 80) batch64.b batch64.c (by decide +kernel)

lemma c254 : Certified 14 16 (cell 50000001280000) :=
  sliceR (reGrid 128) c252 c253 (by decide +kernel)

lemma c255 : Certified 14 16 (cell 100004001280000) :=
  sliceR (reGrid 128) batch64.d batch65.a (by decide +kernel)

lemma c256 : Certified 14 16 (cell 100000001280000) :=
  sliceA (angGrid 160) c254 c255 (by decide +kernel)

lemma c257 : Certified 14 16 (cell 50000002560256) :=
  sliceR (reGrid 384) batch65.b batch65.c (by decide +kernel)

lemma c258 : Certified 14 16 (cell 100000002560256) :=
  sliceA (angGrid 160) c257 batch65.d (by decide +kernel)

lemma c259 : Certified 14 16 (cell 100000002560000) :=
  sliceR (reGrid 256) c256 c258 (by decide +kernel)

lemma c260 : Certified 14 16 (cell 100000005120512) :=
  sliceR (reGrid 768) batch66.a batch66.b (by decide +kernel)

lemma c261 : Certified 14 16 (cell 100000005120000) :=
  sliceR (reGrid 512) c259 c260 (by decide +kernel)

lemma c262 : Certified 14 16 (cell 100000010240000) :=
  sliceR (reGrid 1024) c261 batch66.c (by decide +kernel)

lemma c263 : Certified 14 16 (cell 100000020480000) :=
  sliceR (reGrid 2048) c262 batch66.d (by decide +kernel)

lemma c264 : Certified 14 16 (cell 155008002560000) :=
  sliceR (reGrid 256) batch67.a batch67.b (by decide +kernel)

lemma c265 : Certified 14 16 (cell 210008002560000) :=
  sliceA (angGrid 496) c264 batch67.c (by decide +kernel)

lemma c266 : Certified 14 16 (cell 210008005120000) :=
  sliceR (reGrid 512) c265 batch67.d (by decide +kernel)

lemma c267 : Certified 14 16 (cell 320008005120000) :=
  sliceA (angGrid 672) c266 batch68.a (by decide +kernel)

lemma c268 : Certified 14 16 (cell 320008010240000) :=
  sliceR (reGrid 1024) c267 batch68.b (by decide +kernel)

lemma c269 : Certified 14 16 (cell 320008020480000) :=
  sliceR (reGrid 2048) c268 batch68.c (by decide +kernel)

lemma c270 : Certified 14 16 (cell 680025610240000) :=
  sliceR (reGrid 1024) batch68.d batch69.a (by decide +kernel)

lemma c271 : Certified 14 16 (cell 680025620480000) :=
  sliceR (reGrid 2048) c270 batch69.b (by decide +kernel)

lemma c272 : Certified 14 16 (cell 680008020480000) :=
  sliceA (angGrid 1024) c269 c271 (by decide +kernel)

lemma c273 : Certified 14 16 (cell 680000020480000) :=
  sliceA (angGrid 320) c263 c272 (by decide +kernel)

lemma c274 : Certified 14 16 (cell 1280054420480000) :=
  sliceR (reGrid 2048) batch69.c batch69.d (by decide +kernel)

lemma c275 : Certified 14 16 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c274 batch70.a (by decide +kernel)

lemma c276 : Certified 14 16 (cell 3840160020480000) :=
  sliceA (angGrid 9600) batch70.b batch70.c (by decide +kernel)

lemma c277 : Certified 14 16 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c275 c276 (by decide +kernel)

lemma c278 : Certified 14 16 window :=
  sliceA (angGrid 2176) c273 c277 (by decide +kernel)

lemma c279 : Certified 17 19 (cell 3125000080000) :=
  sliceR (reGrid 8) batch70.d batch71.a (by decide +kernel)

lemma c280 : Certified 17 19 (cell 6250000080000) :=
  sliceA (angGrid 10) c279 batch71.b (by decide +kernel)

lemma c281 : Certified 17 19 (cell 6250000160000) :=
  sliceR (reGrid 16) c280 batch71.c (by decide +kernel)

lemma c282 : Certified 17 19 (cell 12500000160000) :=
  sliceA (angGrid 20) c281 batch71.d (by decide +kernel)

lemma c283 : Certified 17 19 (cell 12500000320000) :=
  sliceR (reGrid 32) c282 batch72.a (by decide +kernel)

lemma c284 : Certified 17 19 (cell 25000000320000) :=
  sliceA (angGrid 40) c283 batch72.b (by decide +kernel)

lemma c285 : Certified 17 19 (cell 25000000640000) :=
  sliceR (reGrid 64) c284 batch72.c (by decide +kernel)

lemma c286 : Certified 17 19 (cell 50000000640000) :=
  sliceA (angGrid 80) c285 batch72.d (by decide +kernel)

lemma c287 : Certified 17 19 (cell 50000001280000) :=
  sliceR (reGrid 128) c286 batch73.a (by decide +kernel)

lemma c288 : Certified 17 19 (cell 100004001280000) :=
  sliceR (reGrid 128) batch73.b batch73.c (by decide +kernel)

lemma c289 : Certified 17 19 (cell 100000001280000) :=
  sliceA (angGrid 160) c287 c288 (by decide +kernel)

lemma c290 : Certified 17 19 (cell 100000002560256) :=
  sliceA (angGrid 160) batch73.d batch74.a (by decide +kernel)

lemma c291 : Certified 17 19 (cell 100000002560000) :=
  sliceR (reGrid 256) c289 c290 (by decide +kernel)

lemma c292 : Certified 17 19 (cell 100000005120000) :=
  sliceR (reGrid 512) c291 batch74.b (by decide +kernel)

lemma c293 : Certified 17 19 (cell 100000010240000) :=
  sliceR (reGrid 1024) c292 batch74.c (by decide +kernel)

lemma c294 : Certified 17 19 (cell 100000020480000) :=
  sliceR (reGrid 2048) c293 batch74.d (by decide +kernel)

lemma c295 : Certified 17 19 (cell 155008002560000) :=
  sliceR (reGrid 256) batch75.a batch75.b (by decide +kernel)

lemma c296 : Certified 17 19 (cell 210008002560000) :=
  sliceA (angGrid 496) c295 batch75.c (by decide +kernel)

lemma c297 : Certified 17 19 (cell 210008005120000) :=
  sliceR (reGrid 512) c296 batch75.d (by decide +kernel)

lemma c298 : Certified 17 19 (cell 320008005120000) :=
  sliceA (angGrid 672) c297 batch76.a (by decide +kernel)

lemma c299 : Certified 17 19 (cell 320008010240000) :=
  sliceR (reGrid 1024) c298 batch76.b (by decide +kernel)

lemma c300 : Certified 17 19 (cell 320008020480000) :=
  sliceR (reGrid 2048) c299 batch76.c (by decide +kernel)

lemma c301 : Certified 17 19 (cell 680025610240000) :=
  sliceR (reGrid 1024) batch76.d batch77.a (by decide +kernel)

lemma c302 : Certified 17 19 (cell 680025620480000) :=
  sliceR (reGrid 2048) c301 batch77.b (by decide +kernel)

lemma c303 : Certified 17 19 (cell 680008020480000) :=
  sliceA (angGrid 1024) c300 c302 (by decide +kernel)

lemma c304 : Certified 17 19 (cell 680000020480000) :=
  sliceA (angGrid 320) c294 c303 (by decide +kernel)

lemma c305 : Certified 17 19 (cell 1280054420480000) :=
  sliceR (reGrid 2048) batch77.c batch77.d (by decide +kernel)

lemma c306 : Certified 17 19 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c305 batch78.a (by decide +kernel)

lemma c307 : Certified 17 19 (cell 3840160020480000) :=
  sliceA (angGrid 9600) batch78.b batch78.c (by decide +kernel)

lemma c308 : Certified 17 19 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c306 c307 (by decide +kernel)

lemma c309 : Certified 17 19 window :=
  sliceA (angGrid 2176) c304 c308 (by decide +kernel)

lemma c310 : Certified 20 23 (cell 3125000080000) :=
  sliceR (reGrid 8) batch78.d batch79.a (by decide +kernel)

lemma c311 : Certified 20 23 (cell 6250000080000) :=
  sliceA (angGrid 10) c310 batch79.b (by decide +kernel)

lemma c312 : Certified 20 23 (cell 6250000160000) :=
  sliceR (reGrid 16) c311 batch79.c (by decide +kernel)

lemma c313 : Certified 20 23 (cell 12500000160000) :=
  sliceA (angGrid 20) c312 batch79.d (by decide +kernel)

lemma c314 : Certified 20 23 (cell 12500000320000) :=
  sliceR (reGrid 32) c313 batch80.a (by decide +kernel)

lemma c315 : Certified 20 23 (cell 25000000320000) :=
  sliceA (angGrid 40) c314 batch80.b (by decide +kernel)

lemma c316 : Certified 20 23 (cell 25000000640000) :=
  sliceR (reGrid 64) c315 batch80.c (by decide +kernel)

lemma c317 : Certified 20 23 (cell 50000000640000) :=
  sliceA (angGrid 80) c316 batch80.d (by decide +kernel)

lemma c318 : Certified 20 23 (cell 50000001280000) :=
  sliceR (reGrid 128) c317 batch81.a (by decide +kernel)

lemma c319 : Certified 20 23 (cell 100004001280000) :=
  sliceR (reGrid 128) batch81.b batch81.c (by decide +kernel)

lemma c320 : Certified 20 23 (cell 100000001280000) :=
  sliceA (angGrid 160) c318 c319 (by decide +kernel)

lemma c321 : Certified 20 23 (cell 100000002560256) :=
  sliceA (angGrid 160) batch81.d batch82.a (by decide +kernel)

lemma c322 : Certified 20 23 (cell 100000002560000) :=
  sliceR (reGrid 256) c320 c321 (by decide +kernel)

lemma c323 : Certified 20 23 (cell 100000005120000) :=
  sliceR (reGrid 512) c322 batch82.b (by decide +kernel)

lemma c324 : Certified 20 23 (cell 100000010240000) :=
  sliceR (reGrid 1024) c323 batch82.c (by decide +kernel)

lemma c325 : Certified 20 23 (cell 100000020480000) :=
  sliceR (reGrid 2048) c324 batch82.d (by decide +kernel)

lemma c326 : Certified 20 23 (cell 155008002560000) :=
  sliceR (reGrid 256) batch83.a batch83.b (by decide +kernel)

lemma c327 : Certified 20 23 (cell 210008002560000) :=
  sliceA (angGrid 496) c326 batch83.c (by decide +kernel)

lemma c328 : Certified 20 23 (cell 210008005120000) :=
  sliceR (reGrid 512) c327 batch83.d (by decide +kernel)

lemma c329 : Certified 20 23 (cell 320008005120000) :=
  sliceA (angGrid 672) c328 batch84.a (by decide +kernel)

lemma c330 : Certified 20 23 (cell 320008010240000) :=
  sliceR (reGrid 1024) c329 batch84.b (by decide +kernel)

lemma c331 : Certified 20 23 (cell 320008020480000) :=
  sliceR (reGrid 2048) c330 batch84.c (by decide +kernel)

lemma c332 : Certified 20 23 (cell 680025610240000) :=
  sliceR (reGrid 1024) batch84.d batch85.a (by decide +kernel)

lemma c333 : Certified 20 23 (cell 680025620480000) :=
  sliceR (reGrid 2048) c332 batch85.b (by decide +kernel)

lemma c334 : Certified 20 23 (cell 680008020480000) :=
  sliceA (angGrid 1024) c331 c333 (by decide +kernel)

lemma c335 : Certified 20 23 (cell 680000020480000) :=
  sliceA (angGrid 320) c325 c334 (by decide +kernel)

lemma c336 : Certified 20 23 (cell 1280054420480000) :=
  sliceR (reGrid 2048) batch85.c batch85.d (by decide +kernel)

lemma c337 : Certified 20 23 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c336 batch86.a (by decide +kernel)

lemma c338 : Certified 20 23 (cell 3840160020480000) :=
  sliceA (angGrid 9600) batch86.b batch86.c (by decide +kernel)

lemma c339 : Certified 20 23 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c337 c338 (by decide +kernel)

lemma c340 : Certified 20 23 window :=
  sliceA (angGrid 2176) c335 c339 (by decide +kernel)

lemma c341 : Certified 24 28 (cell 3125000080000) :=
  sliceR (reGrid 8) batch86.d batch87.a (by decide +kernel)

lemma c342 : Certified 24 28 (cell 6250000080000) :=
  sliceA (angGrid 10) c341 batch87.b (by decide +kernel)

lemma c343 : Certified 24 28 (cell 6250000160000) :=
  sliceR (reGrid 16) c342 batch87.c (by decide +kernel)

lemma c344 : Certified 24 28 (cell 12500000160000) :=
  sliceA (angGrid 20) c343 batch87.d (by decide +kernel)

lemma c345 : Certified 24 28 (cell 12500000320000) :=
  sliceR (reGrid 32) c344 batch88.a (by decide +kernel)

lemma c346 : Certified 24 28 (cell 25000000320000) :=
  sliceA (angGrid 40) c345 batch88.b (by decide +kernel)

lemma c347 : Certified 24 28 (cell 25000000640000) :=
  sliceR (reGrid 64) c346 batch88.c (by decide +kernel)

lemma c348 : Certified 24 28 (cell 50000000640000) :=
  sliceA (angGrid 80) c347 batch88.d (by decide +kernel)

lemma c349 : Certified 24 28 (cell 50000001280000) :=
  sliceR (reGrid 128) c348 batch89.a (by decide +kernel)

lemma c350 : Certified 24 28 (cell 100004001280000) :=
  sliceR (reGrid 128) batch89.b batch89.c (by decide +kernel)

lemma c351 : Certified 24 28 (cell 100000001280000) :=
  sliceA (angGrid 160) c349 c350 (by decide +kernel)

lemma c352 : Certified 24 28 (cell 50000002560256) :=
  sliceR (reGrid 384) batch89.d batch90.a (by decide +kernel)

lemma c353 : Certified 24 28 (cell 100000002560256) :=
  sliceA (angGrid 160) c352 batch90.b (by decide +kernel)

lemma c354 : Certified 24 28 (cell 100000002560000) :=
  sliceR (reGrid 256) c351 c353 (by decide +kernel)

lemma c355 : Certified 24 28 (cell 100000005120000) :=
  sliceR (reGrid 512) c354 batch90.c (by decide +kernel)

lemma c356 : Certified 24 28 (cell 100000010240000) :=
  sliceR (reGrid 1024) c355 batch90.d (by decide +kernel)

lemma c357 : Certified 24 28 (cell 100000020480000) :=
  sliceR (reGrid 2048) c356 batch91.a (by decide +kernel)

lemma c358 : Certified 24 28 (cell 155008002560000) :=
  sliceR (reGrid 256) batch91.b batch91.c (by decide +kernel)

lemma c359 : Certified 24 28 (cell 210008002560000) :=
  sliceA (angGrid 496) c358 batch91.d (by decide +kernel)

lemma c360 : Certified 24 28 (cell 210008005120000) :=
  sliceR (reGrid 512) c359 batch92.a (by decide +kernel)

lemma c361 : Certified 24 28 (cell 320008005120000) :=
  sliceA (angGrid 672) c360 batch92.b (by decide +kernel)

lemma c362 : Certified 24 28 (cell 320008010240000) :=
  sliceR (reGrid 1024) c361 batch92.c (by decide +kernel)

lemma c363 : Certified 24 28 (cell 320008020480000) :=
  sliceR (reGrid 2048) c362 batch92.d (by decide +kernel)

lemma c364 : Certified 24 28 (cell 680025610240000) :=
  sliceR (reGrid 1024) batch93.a batch93.b (by decide +kernel)

lemma c365 : Certified 24 28 (cell 680025620480000) :=
  sliceR (reGrid 2048) c364 batch93.c (by decide +kernel)

lemma c366 : Certified 24 28 (cell 680008020480000) :=
  sliceA (angGrid 1024) c363 c365 (by decide +kernel)

lemma c367 : Certified 24 28 (cell 680000020480000) :=
  sliceA (angGrid 320) c357 c366 (by decide +kernel)

lemma c368 : Certified 24 28 (cell 1280054420480000) :=
  sliceR (reGrid 2048) batch93.d batch94.a (by decide +kernel)

lemma c369 : Certified 24 28 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c368 batch94.b (by decide +kernel)

lemma c370 : Certified 24 28 (cell 3840160020480000) :=
  sliceA (angGrid 9600) batch94.c batch94.d (by decide +kernel)

lemma c371 : Certified 24 28 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c369 c370 (by decide +kernel)

lemma c372 : Certified 24 28 window :=
  sliceA (angGrid 2176) c367 c371 (by decide +kernel)

lemma c373 : Certified 29 34 (cell 3125000080000) :=
  sliceR (reGrid 8) batch95.a batch95.b (by decide +kernel)

lemma c374 : Certified 29 34 (cell 6250000080000) :=
  sliceA (angGrid 10) c373 batch95.c (by decide +kernel)

lemma c375 : Certified 29 34 (cell 6250000160000) :=
  sliceR (reGrid 16) c374 batch95.d (by decide +kernel)

lemma c376 : Certified 29 34 (cell 12500000160000) :=
  sliceA (angGrid 20) c375 batch96.a (by decide +kernel)

lemma c377 : Certified 29 34 (cell 12500000320000) :=
  sliceR (reGrid 32) c376 batch96.b (by decide +kernel)

lemma c378 : Certified 29 34 (cell 25000000320000) :=
  sliceA (angGrid 40) c377 batch96.c (by decide +kernel)

lemma c379 : Certified 29 34 (cell 25000000640000) :=
  sliceR (reGrid 64) c378 batch96.d (by decide +kernel)

lemma c380 : Certified 29 34 (cell 50000000640000) :=
  sliceA (angGrid 80) c379 batch97.a (by decide +kernel)

lemma c381 : Certified 29 34 (cell 50000001280000) :=
  sliceR (reGrid 128) c380 batch97.b (by decide +kernel)

lemma c382 : Certified 29 34 (cell 100004001280000) :=
  sliceR (reGrid 128) batch97.c batch97.d (by decide +kernel)

lemma c383 : Certified 29 34 (cell 100000001280000) :=
  sliceA (angGrid 160) c381 c382 (by decide +kernel)

lemma c384 : Certified 29 34 (cell 50000002560256) :=
  sliceR (reGrid 384) batch98.a batch98.b (by decide +kernel)

lemma c385 : Certified 29 34 (cell 100000002560256) :=
  sliceA (angGrid 160) c384 batch98.c (by decide +kernel)

lemma c386 : Certified 29 34 (cell 100000002560000) :=
  sliceR (reGrid 256) c383 c385 (by decide +kernel)

lemma c387 : Certified 29 34 (cell 100000005120000) :=
  sliceR (reGrid 512) c386 batch98.d (by decide +kernel)

lemma c388 : Certified 29 34 (cell 100000010240000) :=
  sliceR (reGrid 1024) c387 batch99.a (by decide +kernel)

lemma c389 : Certified 29 34 (cell 100000020480000) :=
  sliceR (reGrid 2048) c388 batch99.b (by decide +kernel)

lemma c390 : Certified 29 34 (cell 155008002560000) :=
  sliceR (reGrid 256) batch99.c batch99.d (by decide +kernel)

lemma c391 : Certified 29 34 (cell 210008002560000) :=
  sliceA (angGrid 496) c390 batch100.a (by decide +kernel)

lemma c392 : Certified 29 34 (cell 210008005120000) :=
  sliceR (reGrid 512) c391 batch100.b (by decide +kernel)

lemma c393 : Certified 29 34 (cell 320008005120000) :=
  sliceA (angGrid 672) c392 batch100.c (by decide +kernel)

lemma c394 : Certified 29 34 (cell 320008010240000) :=
  sliceR (reGrid 1024) c393 batch100.d (by decide +kernel)

lemma c395 : Certified 29 34 (cell 320008020480000) :=
  sliceR (reGrid 2048) c394 batch101.a (by decide +kernel)

lemma c396 : Certified 29 34 (cell 680025610240000) :=
  sliceR (reGrid 1024) batch101.b batch101.c (by decide +kernel)

lemma c397 : Certified 29 34 (cell 680025620480000) :=
  sliceR (reGrid 2048) c396 batch101.d (by decide +kernel)

lemma c398 : Certified 29 34 (cell 680008020480000) :=
  sliceA (angGrid 1024) c395 c397 (by decide +kernel)

lemma c399 : Certified 29 34 (cell 680000020480000) :=
  sliceA (angGrid 320) c389 c398 (by decide +kernel)

lemma c400 : Certified 29 34 (cell 1280054420480000) :=
  sliceR (reGrid 2048) batch102.a batch102.b (by decide +kernel)

lemma c401 : Certified 29 34 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c400 batch102.c (by decide +kernel)

lemma c402 : Certified 29 34 (cell 3840160020480000) :=
  sliceA (angGrid 9600) batch102.d batch103.a (by decide +kernel)

lemma c403 : Certified 29 34 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c401 c402 (by decide +kernel)

lemma c404 : Certified 29 34 window :=
  sliceA (angGrid 2176) c399 c403 (by decide +kernel)

lemma c405 : Certified 35 41 (cell 6250000160000) :=
  sliceR (reGrid 16) batch103.b batch103.c (by decide +kernel)

lemma c406 : Certified 35 41 (cell 12500000160000) :=
  sliceA (angGrid 20) c405 batch103.d (by decide +kernel)

lemma c407 : Certified 35 41 (cell 12500000320000) :=
  sliceR (reGrid 32) c406 batch104.a (by decide +kernel)

lemma c408 : Certified 35 41 (cell 25000000320000) :=
  sliceA (angGrid 40) c407 batch104.b (by decide +kernel)

lemma c409 : Certified 35 41 (cell 25000000640000) :=
  sliceR (reGrid 64) c408 batch104.c (by decide +kernel)

lemma c410 : Certified 35 41 (cell 50000000640000) :=
  sliceA (angGrid 80) c409 batch104.d (by decide +kernel)

lemma c411 : Certified 35 41 (cell 50000001280000) :=
  sliceR (reGrid 128) c410 batch105.a (by decide +kernel)

lemma c412 : Certified 35 41 (cell 100004001280000) :=
  sliceR (reGrid 128) batch105.b batch105.c (by decide +kernel)

lemma c413 : Certified 35 41 (cell 100000001280000) :=
  sliceA (angGrid 160) c411 c412 (by decide +kernel)

lemma c414 : Certified 35 41 (cell 50000002560256) :=
  sliceR (reGrid 384) batch105.d batch106.a (by decide +kernel)

lemma c415 : Certified 35 41 (cell 100000002560256) :=
  sliceA (angGrid 160) c414 batch106.b (by decide +kernel)

lemma c416 : Certified 35 41 (cell 100000002560000) :=
  sliceR (reGrid 256) c413 c415 (by decide +kernel)

lemma c417 : Certified 35 41 (cell 100000005120000) :=
  sliceR (reGrid 512) c416 batch106.c (by decide +kernel)

lemma c418 : Certified 35 41 (cell 100000010240000) :=
  sliceR (reGrid 1024) c417 batch106.d (by decide +kernel)

lemma c419 : Certified 35 41 (cell 100000020480000) :=
  sliceR (reGrid 2048) c418 batch107.a (by decide +kernel)

lemma c420 : Certified 35 41 (cell 155008002560000) :=
  sliceR (reGrid 256) batch107.b batch107.c (by decide +kernel)

lemma c421 : Certified 35 41 (cell 210008002560000) :=
  sliceA (angGrid 496) c420 batch107.d (by decide +kernel)

lemma c422 : Certified 35 41 (cell 210008005120000) :=
  sliceR (reGrid 512) c421 batch108.a (by decide +kernel)

lemma c423 : Certified 35 41 (cell 320008005120000) :=
  sliceA (angGrid 672) c422 batch108.b (by decide +kernel)

lemma c424 : Certified 35 41 (cell 320008010240000) :=
  sliceR (reGrid 1024) c423 batch108.c (by decide +kernel)

lemma c425 : Certified 35 41 (cell 320008020480000) :=
  sliceR (reGrid 2048) c424 batch108.d (by decide +kernel)

lemma c426 : Certified 35 41 (cell 680025610240000) :=
  sliceR (reGrid 1024) batch109.a batch109.b (by decide +kernel)

lemma c427 : Certified 35 41 (cell 680025620480000) :=
  sliceR (reGrid 2048) c426 batch109.c (by decide +kernel)

lemma c428 : Certified 35 41 (cell 680008020480000) :=
  sliceA (angGrid 1024) c425 c427 (by decide +kernel)

lemma c429 : Certified 35 41 (cell 680000020480000) :=
  sliceA (angGrid 320) c419 c428 (by decide +kernel)

lemma c430 : Certified 35 41 (cell 1280054420480000) :=
  sliceR (reGrid 2048) batch109.d batch110.a (by decide +kernel)

lemma c431 : Certified 35 41 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c430 batch110.b (by decide +kernel)

lemma c432 : Certified 35 41 (cell 3840160020480000) :=
  sliceA (angGrid 9600) batch110.c batch110.d (by decide +kernel)

lemma c433 : Certified 35 41 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c431 c432 (by decide +kernel)

lemma c434 : Certified 35 41 window :=
  sliceA (angGrid 2176) c429 c433 (by decide +kernel)

lemma c435 : Certified 42 49 (cell 6250000160000) :=
  sliceR (reGrid 16) batch111.a batch111.b (by decide +kernel)

lemma c436 : Certified 42 49 (cell 12500000160000) :=
  sliceA (angGrid 20) c435 batch111.c (by decide +kernel)

lemma c437 : Certified 42 49 (cell 12500000320000) :=
  sliceR (reGrid 32) c436 batch111.d (by decide +kernel)

lemma c438 : Certified 42 49 (cell 25000000320000) :=
  sliceA (angGrid 40) c437 batch112.a (by decide +kernel)

lemma c439 : Certified 42 49 (cell 25000000640000) :=
  sliceR (reGrid 64) c438 batch112.b (by decide +kernel)

lemma c440 : Certified 42 49 (cell 50000000640000) :=
  sliceA (angGrid 80) c439 batch112.c (by decide +kernel)

lemma c441 : Certified 42 49 (cell 50000001280000) :=
  sliceR (reGrid 128) c440 batch112.d (by decide +kernel)

lemma c442 : Certified 42 49 (cell 100004001280000) :=
  sliceR (reGrid 128) batch113.a batch113.b (by decide +kernel)

lemma c443 : Certified 42 49 (cell 100000001280000) :=
  sliceA (angGrid 160) c441 c442 (by decide +kernel)

lemma c444 : Certified 42 49 (cell 50000002560256) :=
  sliceR (reGrid 384) batch113.c batch113.d (by decide +kernel)

lemma c445 : Certified 42 49 (cell 100000002560256) :=
  sliceA (angGrid 160) c444 batch114.a (by decide +kernel)

lemma c446 : Certified 42 49 (cell 100000002560000) :=
  sliceR (reGrid 256) c443 c445 (by decide +kernel)

lemma c447 : Certified 42 49 (cell 100000005120000) :=
  sliceR (reGrid 512) c446 batch114.b (by decide +kernel)

lemma c448 : Certified 42 49 (cell 100000010240000) :=
  sliceR (reGrid 1024) c447 batch114.c (by decide +kernel)

lemma c449 : Certified 42 49 (cell 100000020480000) :=
  sliceR (reGrid 2048) c448 batch114.d (by decide +kernel)

lemma c450 : Certified 42 49 (cell 155008002560000) :=
  sliceR (reGrid 256) batch115.a batch115.b (by decide +kernel)

lemma c451 : Certified 42 49 (cell 210008002560000) :=
  sliceA (angGrid 496) c450 batch115.c (by decide +kernel)

lemma c452 : Certified 42 49 (cell 210008005120000) :=
  sliceR (reGrid 512) c451 batch115.d (by decide +kernel)

lemma c453 : Certified 42 49 (cell 320008005120000) :=
  sliceA (angGrid 672) c452 batch116.a (by decide +kernel)

lemma c454 : Certified 42 49 (cell 320008010240000) :=
  sliceR (reGrid 1024) c453 batch116.b (by decide +kernel)

lemma c455 : Certified 42 49 (cell 320008020480000) :=
  sliceR (reGrid 2048) c454 batch116.c (by decide +kernel)

lemma c456 : Certified 42 49 (cell 680025610240000) :=
  sliceR (reGrid 1024) batch116.d batch117.a (by decide +kernel)

lemma c457 : Certified 42 49 (cell 680025620480000) :=
  sliceR (reGrid 2048) c456 batch117.b (by decide +kernel)

lemma c458 : Certified 42 49 (cell 680008020480000) :=
  sliceA (angGrid 1024) c455 c457 (by decide +kernel)

lemma c459 : Certified 42 49 (cell 680000020480000) :=
  sliceA (angGrid 320) c449 c458 (by decide +kernel)

lemma c460 : Certified 42 49 (cell 1280054410240000) :=
  sliceA (angGrid 3136) batch117.c batch117.d (by decide +kernel)

lemma c461 : Certified 42 49 (cell 1280054420480000) :=
  sliceR (reGrid 2048) c460 batch118.a (by decide +kernel)

lemma c462 : Certified 42 49 (cell 2000102420480000) :=
  sliceR (reGrid 2048) batch118.b batch118.c (by decide +kernel)

lemma c463 : Certified 42 49 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c461 c462 (by decide +kernel)

lemma c464 : Certified 42 49 (cell 3840160020480000) :=
  sliceA (angGrid 9600) batch118.d batch119.a (by decide +kernel)

lemma c465 : Certified 42 49 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c463 c464 (by decide +kernel)

lemma c466 : Certified 42 49 window :=
  sliceA (angGrid 2176) c459 c465 (by decide +kernel)

lemma c467 : Certified 50 58 (cell 6250000160000) :=
  sliceR (reGrid 16) batch119.b batch119.c (by decide +kernel)

lemma c468 : Certified 50 58 (cell 12500000160000) :=
  sliceA (angGrid 20) c467 batch119.d (by decide +kernel)

lemma c469 : Certified 50 58 (cell 12500000320000) :=
  sliceR (reGrid 32) c468 batch120.a (by decide +kernel)

lemma c470 : Certified 50 58 (cell 25000000320000) :=
  sliceA (angGrid 40) c469 batch120.b (by decide +kernel)

lemma c471 : Certified 50 58 (cell 25000000640000) :=
  sliceR (reGrid 64) c470 batch120.c (by decide +kernel)

lemma c472 : Certified 50 58 (cell 50000000640000) :=
  sliceA (angGrid 80) c471 batch120.d (by decide +kernel)

lemma c473 : Certified 50 58 (cell 50000001280000) :=
  sliceR (reGrid 128) c472 batch121.a (by decide +kernel)

lemma c474 : Certified 50 58 (cell 100004001280000) :=
  sliceR (reGrid 128) batch121.b batch121.c (by decide +kernel)

lemma c475 : Certified 50 58 (cell 100000001280000) :=
  sliceA (angGrid 160) c473 c474 (by decide +kernel)

lemma c476 : Certified 50 58 (cell 50000002560256) :=
  sliceR (reGrid 384) batch121.d batch122.a (by decide +kernel)

lemma c477 : Certified 50 58 (cell 100000002560256) :=
  sliceA (angGrid 160) c476 batch122.b (by decide +kernel)

lemma c478 : Certified 50 58 (cell 100000002560000) :=
  sliceR (reGrid 256) c475 c477 (by decide +kernel)

lemma c479 : Certified 50 58 (cell 100000003840512) :=
  sliceA (angGrid 160) batch122.c batch122.d (by decide +kernel)

lemma c480 : Certified 50 58 (cell 100000005120512) :=
  sliceR (reGrid 768) c479 batch123.a (by decide +kernel)

lemma c481 : Certified 50 58 (cell 100000005120000) :=
  sliceR (reGrid 512) c478 c480 (by decide +kernel)

lemma c482 : Certified 50 58 (cell 100000010240000) :=
  sliceR (reGrid 1024) c481 batch123.b (by decide +kernel)

lemma c483 : Certified 50 58 (cell 100000020480000) :=
  sliceR (reGrid 2048) c482 batch123.c (by decide +kernel)

lemma c484 : Certified 50 58 (cell 155008002560000) :=
  sliceR (reGrid 256) batch123.d batch124.a (by decide +kernel)

lemma c485 : Certified 50 58 (cell 210008002560000) :=
  sliceA (angGrid 496) c484 batch124.b (by decide +kernel)

lemma c486 : Certified 50 58 (cell 210008005120000) :=
  sliceR (reGrid 512) c485 batch124.c (by decide +kernel)

lemma c487 : Certified 50 58 (cell 320008005120000) :=
  sliceA (angGrid 672) c486 batch124.d (by decide +kernel)

lemma c488 : Certified 50 58 (cell 320008010240000) :=
  sliceR (reGrid 1024) c487 batch125.a (by decide +kernel)

lemma c489 : Certified 50 58 (cell 320008020480000) :=
  sliceR (reGrid 2048) c488 batch125.b (by decide +kernel)

lemma c490 : Certified 50 58 (cell 680025605120000) :=
  sliceA (angGrid 1600) batch125.c batch125.d (by decide +kernel)

lemma c491 : Certified 50 58 (cell 680025610241024) :=
  sliceA (angGrid 1600) batch126.a batch126.b (by decide +kernel)

lemma c492 : Certified 50 58 (cell 680025610240000) :=
  sliceR (reGrid 1024) c490 c491 (by decide +kernel)

lemma c493 : Certified 50 58 (cell 680025620480000) :=
  sliceR (reGrid 2048) c492 batch126.c (by decide +kernel)

lemma c494 : Certified 50 58 (cell 680008020480000) :=
  sliceA (angGrid 1024) c489 c493 (by decide +kernel)

lemma c495 : Certified 50 58 (cell 680000020480000) :=
  sliceA (angGrid 320) c483 c494 (by decide +kernel)

lemma c496 : Certified 50 58 (cell 980054410240000) :=
  sliceR (reGrid 1024) batch126.d batch127.a (by decide +kernel)

lemma c497 : Certified 50 58 (cell 1280054410240000) :=
  sliceA (angGrid 3136) c496 batch127.b (by decide +kernel)

lemma c498 : Certified 50 58 (cell 1280054420480000) :=
  sliceR (reGrid 2048) c497 batch127.c (by decide +kernel)

lemma c499 : Certified 50 58 (cell 2000102420480000) :=
  sliceR (reGrid 2048) batch127.d batch128.a (by decide +kernel)

lemma c500 : Certified 50 58 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c498 c499 (by decide +kernel)

lemma c501 : Certified 50 58 (cell 3000160020480000) :=
  sliceA (angGrid 8000) batch128.b batch128.c (by decide +kernel)

lemma c502 : Certified 50 58 (cell 3840160020480000) :=
  sliceA (angGrid 9600) c501 batch128.d (by decide +kernel)

lemma c503 : Certified 50 58 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c500 c502 (by decide +kernel)

lemma c504 : Certified 50 58 window :=
  sliceA (angGrid 2176) c495 c503 (by decide +kernel)

lemma c505 : Certified 59 68 (cell 6250000160000) :=
  sliceR (reGrid 16) batch129.a batch129.b (by decide +kernel)

lemma c506 : Certified 59 68 (cell 12500000160000) :=
  sliceA (angGrid 20) c505 batch129.c (by decide +kernel)

lemma c507 : Certified 59 68 (cell 12500000320000) :=
  sliceR (reGrid 32) c506 batch129.d (by decide +kernel)

lemma c508 : Certified 59 68 (cell 25000000320000) :=
  sliceA (angGrid 40) c507 batch130.a (by decide +kernel)

lemma c509 : Certified 59 68 (cell 25000000640000) :=
  sliceR (reGrid 64) c508 batch130.b (by decide +kernel)

lemma c510 : Certified 59 68 (cell 50000000640000) :=
  sliceA (angGrid 80) c509 batch130.c (by decide +kernel)

lemma c511 : Certified 59 68 (cell 50000001280000) :=
  sliceR (reGrid 128) c510 batch130.d (by decide +kernel)

lemma c512 : Certified 59 68 (cell 100004001280000) :=
  sliceR (reGrid 128) batch131.a batch131.b (by decide +kernel)

lemma c513 : Certified 59 68 (cell 100000001280000) :=
  sliceA (angGrid 160) c511 c512 (by decide +kernel)

lemma c514 : Certified 59 68 (cell 50000001920256) :=
  sliceA (angGrid 80) batch131.c batch131.d (by decide +kernel)

lemma c515 : Certified 59 68 (cell 50000002560256) :=
  sliceR (reGrid 384) c514 batch132.a (by decide +kernel)

lemma c516 : Certified 59 68 (cell 100000002560256) :=
  sliceA (angGrid 160) c515 batch132.b (by decide +kernel)

lemma c517 : Certified 59 68 (cell 100000002560000) :=
  sliceR (reGrid 256) c513 c516 (by decide +kernel)

lemma c518 : Certified 59 68 (cell 100000003840512) :=
  sliceA (angGrid 160) batch132.c batch132.d (by decide +kernel)

lemma c519 : Certified 59 68 (cell 100000005120512) :=
  sliceR (reGrid 768) c518 batch133.a (by decide +kernel)

lemma c520 : Certified 59 68 (cell 100000005120000) :=
  sliceR (reGrid 512) c517 c519 (by decide +kernel)

lemma c521 : Certified 59 68 (cell 100000010240000) :=
  sliceR (reGrid 1024) c520 batch133.b (by decide +kernel)

lemma c522 : Certified 59 68 (cell 100000020480000) :=
  sliceR (reGrid 2048) c521 batch133.c (by decide +kernel)

lemma c523 : Certified 59 68 (cell 155008002560000) :=
  sliceR (reGrid 256) batch133.d batch134.a (by decide +kernel)

lemma c524 : Certified 59 68 (cell 210008002560000) :=
  sliceA (angGrid 496) c523 batch134.b (by decide +kernel)

lemma c525 : Certified 59 68 (cell 210008005120000) :=
  sliceR (reGrid 512) c524 batch134.c (by decide +kernel)

lemma c526 : Certified 59 68 (cell 320016805120000) :=
  sliceR (reGrid 512) batch134.d batch135.a (by decide +kernel)

lemma c527 : Certified 59 68 (cell 320008005120000) :=
  sliceA (angGrid 672) c525 c526 (by decide +kernel)

lemma c528 : Certified 59 68 (cell 320008010240000) :=
  sliceR (reGrid 1024) c527 batch135.b (by decide +kernel)

lemma c529 : Certified 59 68 (cell 320008020480000) :=
  sliceR (reGrid 2048) c528 batch135.c (by decide +kernel)

lemma c530 : Certified 59 68 (cell 680025605120000) :=
  sliceA (angGrid 1600) batch135.d batch136.a (by decide +kernel)

lemma c531 : Certified 59 68 (cell 680025610241024) :=
  sliceA (angGrid 1600) batch136.b batch136.c (by decide +kernel)

lemma c532 : Certified 59 68 (cell 680025610240000) :=
  sliceR (reGrid 1024) c530 c531 (by decide +kernel)

lemma c533 : Certified 59 68 (cell 680025620480000) :=
  sliceR (reGrid 2048) c532 batch136.d (by decide +kernel)

lemma c534 : Certified 59 68 (cell 680008020480000) :=
  sliceA (angGrid 1024) c529 c533 (by decide +kernel)

lemma c535 : Certified 59 68 (cell 680000020480000) :=
  sliceA (angGrid 320) c522 c534 (by decide +kernel)

lemma c536 : Certified 59 68 (cell 980054410240000) :=
  sliceR (reGrid 1024) batch137.a batch137.b (by decide +kernel)

lemma c537 : Certified 59 68 (cell 1280054410240000) :=
  sliceA (angGrid 3136) c536 batch137.c (by decide +kernel)

lemma c538 : Certified 59 68 (cell 1280054420480000) :=
  sliceR (reGrid 2048) c537 batch137.d (by decide +kernel)

lemma c539 : Certified 59 68 (cell 2000102420480000) :=
  sliceR (reGrid 2048) batch138.a batch138.b (by decide +kernel)

lemma c540 : Certified 59 68 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c538 c539 (by decide +kernel)

lemma c541 : Certified 59 68 (cell 3000160020480000) :=
  sliceA (angGrid 8000) batch138.c batch138.d (by decide +kernel)

lemma c542 : Certified 59 68 (cell 3840160020480000) :=
  sliceA (angGrid 9600) c541 batch139.a (by decide +kernel)

lemma c543 : Certified 59 68 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c540 c542 (by decide +kernel)

lemma c544 : Certified 59 68 window :=
  sliceA (angGrid 2176) c535 c543 (by decide +kernel)

lemma c545 : Certified 69 77 (cell 6250000160000) :=
  sliceR (reGrid 16) batch139.b batch139.c (by decide +kernel)

lemma c546 : Certified 69 77 (cell 12500000160000) :=
  sliceA (angGrid 20) c545 batch139.d (by decide +kernel)

lemma c547 : Certified 69 77 (cell 12500000320000) :=
  sliceR (reGrid 32) c546 batch140.a (by decide +kernel)

lemma c548 : Certified 69 77 (cell 25000000320000) :=
  sliceA (angGrid 40) c547 batch140.b (by decide +kernel)

lemma c549 : Certified 69 77 (cell 25000000640000) :=
  sliceR (reGrid 64) c548 batch140.c (by decide +kernel)

lemma c550 : Certified 69 77 (cell 50000000640000) :=
  sliceA (angGrid 80) c549 batch140.d (by decide +kernel)

lemma c551 : Certified 69 77 (cell 50000001280000) :=
  sliceR (reGrid 128) c550 batch141.a (by decide +kernel)

lemma c552 : Certified 69 77 (cell 100004001280000) :=
  sliceR (reGrid 128) batch141.b batch141.c (by decide +kernel)

lemma c553 : Certified 69 77 (cell 100000001280000) :=
  sliceA (angGrid 160) c551 c552 (by decide +kernel)

lemma c554 : Certified 69 77 (cell 50000001920256) :=
  sliceA (angGrid 80) batch141.d batch142.a (by decide +kernel)

lemma c555 : Certified 69 77 (cell 50000002560256) :=
  sliceR (reGrid 384) c554 batch142.b (by decide +kernel)

lemma c556 : Certified 69 77 (cell 100000002560256) :=
  sliceA (angGrid 160) c555 batch142.c (by decide +kernel)

lemma c557 : Certified 69 77 (cell 100000002560000) :=
  sliceR (reGrid 256) c553 c556 (by decide +kernel)

lemma c558 : Certified 69 77 (cell 50000003840512) :=
  sliceR (reGrid 640) batch142.d batch143.a (by decide +kernel)

lemma c559 : Certified 69 77 (cell 100000003840512) :=
  sliceA (angGrid 160) c558 batch143.b (by decide +kernel)

lemma c560 : Certified 69 77 (cell 100000005120512) :=
  sliceR (reGrid 768) c559 batch143.c (by decide +kernel)

lemma c561 : Certified 69 77 (cell 100000005120000) :=
  sliceR (reGrid 512) c557 c560 (by decide +kernel)

lemma c562 : Certified 69 77 (cell 100000010240000) :=
  sliceR (reGrid 1024) c561 batch143.d (by decide +kernel)

lemma c563 : Certified 69 77 (cell 100000020480000) :=
  sliceR (reGrid 2048) c562 batch144.a (by decide +kernel)

lemma c564 : Certified 69 77 (cell 155008002560000) :=
  sliceR (reGrid 256) batch144.b batch144.c (by decide +kernel)

lemma c565 : Certified 69 77 (cell 210008002560000) :=
  sliceA (angGrid 496) c564 batch144.d (by decide +kernel)

lemma c566 : Certified 69 77 (cell 210008005120000) :=
  sliceR (reGrid 512) c565 batch145.a (by decide +kernel)

lemma c567 : Certified 69 77 (cell 320016805120000) :=
  sliceR (reGrid 512) batch145.b batch145.c (by decide +kernel)

lemma c568 : Certified 69 77 (cell 320008005120000) :=
  sliceA (angGrid 672) c566 c567 (by decide +kernel)

lemma c569 : Certified 69 77 (cell 320008010240000) :=
  sliceR (reGrid 1024) c568 batch145.d (by decide +kernel)

lemma c570 : Certified 69 77 (cell 320008020480000) :=
  sliceR (reGrid 2048) c569 batch146.a (by decide +kernel)

lemma c571 : Certified 69 77 (cell 680025605120000) :=
  sliceA (angGrid 1600) batch146.b batch146.c (by decide +kernel)

lemma c572 : Certified 69 77 (cell 500025610241024) :=
  sliceR (reGrid 1536) batch146.d batch147.a (by decide +kernel)

lemma c573 : Certified 69 77 (cell 680025610241024) :=
  sliceA (angGrid 1600) c572 batch147.b (by decide +kernel)

lemma c574 : Certified 69 77 (cell 680025610240000) :=
  sliceR (reGrid 1024) c571 c573 (by decide +kernel)

lemma c575 : Certified 69 77 (cell 680025620480000) :=
  sliceR (reGrid 2048) c574 batch147.c (by decide +kernel)

lemma c576 : Certified 69 77 (cell 680008020480000) :=
  sliceA (angGrid 1024) c570 c575 (by decide +kernel)

lemma c577 : Certified 69 77 (cell 680000020480000) :=
  sliceA (angGrid 320) c563 c576 (by decide +kernel)

lemma c578 : Certified 69 77 (cell 980054410240000) :=
  sliceR (reGrid 1024) batch147.d batch148.a (by decide +kernel)

lemma c579 : Certified 69 77 (cell 1280054410240000) :=
  sliceA (angGrid 3136) c578 batch148.b (by decide +kernel)

lemma c580 : Certified 69 77 (cell 1280054420480000) :=
  sliceR (reGrid 2048) c579 batch148.c (by decide +kernel)

lemma c581 : Certified 69 77 (cell 2000102410240000) :=
  sliceA (angGrid 5248) batch148.d batch149.a (by decide +kernel)

lemma c582 : Certified 69 77 (cell 2000102420480000) :=
  sliceR (reGrid 2048) c581 batch149.b (by decide +kernel)

lemma c583 : Certified 69 77 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c580 c582 (by decide +kernel)

lemma c584 : Certified 69 77 (cell 3000160020480000) :=
  sliceA (angGrid 8000) batch149.c batch149.d (by decide +kernel)

lemma c585 : Certified 69 77 (cell 3840160020480000) :=
  sliceA (angGrid 9600) c584 batch150.a (by decide +kernel)

lemma c586 : Certified 69 77 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c583 c585 (by decide +kernel)

lemma c587 : Certified 69 77 window :=
  sliceA (angGrid 2176) c577 c586 (by decide +kernel)

lemma c588 : Certified 78 85 (cell 6250000160000) :=
  sliceR (reGrid 16) batch150.b batch150.c (by decide +kernel)

lemma c589 : Certified 78 85 (cell 12500000160000) :=
  sliceA (angGrid 20) c588 batch150.d (by decide +kernel)

lemma c590 : Certified 78 85 (cell 12500000320000) :=
  sliceR (reGrid 32) c589 batch151.a (by decide +kernel)

lemma c591 : Certified 78 85 (cell 25000000320000) :=
  sliceA (angGrid 40) c590 batch151.b (by decide +kernel)

lemma c592 : Certified 78 85 (cell 25000000640000) :=
  sliceR (reGrid 64) c591 batch151.c (by decide +kernel)

lemma c593 : Certified 78 85 (cell 50000000640000) :=
  sliceA (angGrid 80) c592 batch151.d (by decide +kernel)

lemma c594 : Certified 78 85 (cell 50000001280000) :=
  sliceR (reGrid 128) c593 batch152.a (by decide +kernel)

lemma c595 : Certified 78 85 (cell 100004001280000) :=
  sliceR (reGrid 128) batch152.b batch152.c (by decide +kernel)

lemma c596 : Certified 78 85 (cell 100000001280000) :=
  sliceA (angGrid 160) c594 c595 (by decide +kernel)

lemma c597 : Certified 78 85 (cell 50000001920256) :=
  sliceA (angGrid 80) batch152.d batch153.a (by decide +kernel)

lemma c598 : Certified 78 85 (cell 25000002560384) :=
  sliceR (reGrid 448) batch153.b batch153.c (by decide +kernel)

lemma c599 : Certified 78 85 (cell 50000002560384) :=
  sliceA (angGrid 80) c598 batch153.d (by decide +kernel)

lemma c600 : Certified 78 85 (cell 50000002560256) :=
  sliceR (reGrid 384) c597 c599 (by decide +kernel)

lemma c601 : Certified 78 85 (cell 100000002560256) :=
  sliceA (angGrid 160) c600 batch154.a (by decide +kernel)

lemma c602 : Certified 78 85 (cell 100000002560000) :=
  sliceR (reGrid 256) c596 c601 (by decide +kernel)

lemma c603 : Certified 78 85 (cell 50000003840512) :=
  sliceR (reGrid 640) batch154.b batch154.c (by decide +kernel)

lemma c604 : Certified 78 85 (cell 100000003840512) :=
  sliceA (angGrid 160) c603 batch154.d (by decide +kernel)

lemma c605 : Certified 78 85 (cell 100000005120512) :=
  sliceR (reGrid 768) c604 batch155.a (by decide +kernel)

lemma c606 : Certified 78 85 (cell 100000005120000) :=
  sliceR (reGrid 512) c602 c605 (by decide +kernel)

lemma c607 : Certified 78 85 (cell 100000010240000) :=
  sliceR (reGrid 1024) c606 batch155.b (by decide +kernel)

lemma c608 : Certified 78 85 (cell 100000020480000) :=
  sliceR (reGrid 2048) c607 batch155.c (by decide +kernel)

lemma c609 : Certified 78 85 (cell 155008002560000) :=
  sliceR (reGrid 256) batch155.d batch156.a (by decide +kernel)

lemma c610 : Certified 78 85 (cell 210008002560000) :=
  sliceA (angGrid 496) c609 batch156.b (by decide +kernel)

lemma c611 : Certified 78 85 (cell 210008005120000) :=
  sliceR (reGrid 512) c610 batch156.c (by decide +kernel)

lemma c612 : Certified 78 85 (cell 320016805120000) :=
  sliceR (reGrid 512) batch156.d batch157.a (by decide +kernel)

lemma c613 : Certified 78 85 (cell 320008005120000) :=
  sliceA (angGrid 672) c611 c612 (by decide +kernel)

lemma c614 : Certified 78 85 (cell 320008010240000) :=
  sliceR (reGrid 1024) c613 batch157.b (by decide +kernel)

lemma c615 : Certified 78 85 (cell 320008020480000) :=
  sliceR (reGrid 2048) c614 batch157.c (by decide +kernel)

lemma c616 : Certified 78 85 (cell 500025605120000) :=
  sliceR (reGrid 512) batch157.d batch158.a (by decide +kernel)

lemma c617 : Certified 78 85 (cell 680040005120000) :=
  sliceR (reGrid 512) batch158.b batch158.c (by decide +kernel)

lemma c618 : Certified 78 85 (cell 680025605120000) :=
  sliceA (angGrid 1600) c616 c617 (by decide +kernel)

lemma c619 : Certified 78 85 (cell 500025607681024) :=
  sliceA (angGrid 1312) batch158.d batch159.a (by decide +kernel)

lemma c620 : Certified 78 85 (cell 500025610241024) :=
  sliceR (reGrid 1536) c619 batch159.b (by decide +kernel)

lemma c621 : Certified 78 85 (cell 680040007681024) :=
  sliceA (angGrid 1888) batch159.c batch159.d (by decide +kernel)

lemma c622 : Certified 78 85 (cell 680040010241024) :=
  sliceR (reGrid 1536) c621 batch160.a (by decide +kernel)

lemma c623 : Certified 78 85 (cell 680025610241024) :=
  sliceA (angGrid 1600) c620 c622 (by decide +kernel)

lemma c624 : Certified 78 85 (cell 680025610240000) :=
  sliceR (reGrid 1024) c618 c623 (by decide +kernel)

lemma c625 : Certified 78 85 (cell 680025620480000) :=
  sliceR (reGrid 2048) c624 batch160.b (by decide +kernel)

lemma c626 : Certified 78 85 (cell 680008020480000) :=
  sliceA (angGrid 1024) c615 c625 (by decide +kernel)

lemma c627 : Certified 78 85 (cell 680000020480000) :=
  sliceA (angGrid 320) c608 c626 (by decide +kernel)

lemma c628 : Certified 78 85 (cell 980054410240000) :=
  sliceR (reGrid 1024) batch160.c batch160.d (by decide +kernel)

lemma c629 : Certified 78 85 (cell 1280054410240000) :=
  sliceA (angGrid 3136) c628 batch161.a (by decide +kernel)

lemma c630 : Certified 78 85 (cell 1280054420480000) :=
  sliceR (reGrid 2048) c629 batch161.b (by decide +kernel)

lemma c631 : Certified 78 85 (cell 2000102410240000) :=
  sliceA (angGrid 5248) batch161.c batch161.d (by decide +kernel)

lemma c632 : Certified 78 85 (cell 2000102420480000) :=
  sliceR (reGrid 2048) c631 batch162.a (by decide +kernel)

lemma c633 : Certified 78 85 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c630 c632 (by decide +kernel)

lemma c634 : Certified 78 85 (cell 3000160020480000) :=
  sliceA (angGrid 8000) batch162.b batch162.c (by decide +kernel)

lemma c635 : Certified 78 85 (cell 3840160020480000) :=
  sliceA (angGrid 9600) c634 batch162.d (by decide +kernel)

lemma c636 : Certified 78 85 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c633 c635 (by decide +kernel)

lemma c637 : Certified 78 85 window :=
  sliceA (angGrid 2176) c627 c636 (by decide +kernel)

lemma c638 : Certified 86 89 (cell 6250000160000) :=
  sliceR (reGrid 16) batch163.a batch163.b (by decide +kernel)

lemma c639 : Certified 86 89 (cell 12500000160000) :=
  sliceA (angGrid 20) c638 batch163.c (by decide +kernel)

lemma c640 : Certified 86 89 (cell 12500000320000) :=
  sliceR (reGrid 32) c639 batch163.d (by decide +kernel)

lemma c641 : Certified 86 89 (cell 25000000320000) :=
  sliceA (angGrid 40) c640 batch164.a (by decide +kernel)

lemma c642 : Certified 86 89 (cell 25000000640000) :=
  sliceR (reGrid 64) c641 batch164.b (by decide +kernel)

lemma c643 : Certified 86 89 (cell 50000000640000) :=
  sliceA (angGrid 80) c642 batch164.c (by decide +kernel)

lemma c644 : Certified 86 89 (cell 50000001280000) :=
  sliceR (reGrid 128) c643 batch164.d (by decide +kernel)

lemma c645 : Certified 86 89 (cell 100004001280000) :=
  sliceR (reGrid 128) batch165.a batch165.b (by decide +kernel)

lemma c646 : Certified 86 89 (cell 100000001280000) :=
  sliceA (angGrid 160) c644 c645 (by decide +kernel)

lemma c647 : Certified 86 89 (cell 25000002560384) :=
  sliceR (reGrid 448) batch165.d batch166.a (by decide +kernel)

lemma c648 : Certified 86 89 (cell 50000002560384) :=
  sliceA (angGrid 80) c647 batch166.b (by decide +kernel)

lemma c649 : Certified 86 89 (cell 50000002560256) :=
  sliceR (reGrid 384) batch165.c c648 (by decide +kernel)

lemma c650 : Certified 86 89 (cell 100000002560256) :=
  sliceA (angGrid 160) c649 batch166.c (by decide +kernel)

lemma c651 : Certified 86 89 (cell 100000002560000) :=
  sliceR (reGrid 256) c646 c650 (by decide +kernel)

lemma c652 : Certified 86 89 (cell 50000003840512) :=
  sliceR (reGrid 640) batch166.d batch167.a (by decide +kernel)

lemma c653 : Certified 86 89 (cell 100000003840512) :=
  sliceA (angGrid 160) c652 batch167.b (by decide +kernel)

lemma c654 : Certified 86 89 (cell 100000005120512) :=
  sliceR (reGrid 768) c653 batch167.c (by decide +kernel)

lemma c655 : Certified 86 89 (cell 100000005120000) :=
  sliceR (reGrid 512) c651 c654 (by decide +kernel)

lemma c656 : Certified 86 89 (cell 100000010240000) :=
  sliceR (reGrid 1024) c655 batch167.d (by decide +kernel)

lemma c657 : Certified 86 89 (cell 100000020480000) :=
  sliceR (reGrid 2048) c656 batch168.a (by decide +kernel)

lemma c658 : Certified 86 89 (cell 155008002560000) :=
  sliceR (reGrid 256) batch168.b batch168.c (by decide +kernel)

lemma c659 : Certified 86 89 (cell 210008002560000) :=
  sliceA (angGrid 496) c658 batch168.d (by decide +kernel)

lemma c660 : Certified 86 89 (cell 210008005120000) :=
  sliceR (reGrid 512) c659 batch169.a (by decide +kernel)

lemma c661 : Certified 86 89 (cell 320016805120000) :=
  sliceR (reGrid 512) batch169.b batch169.c (by decide +kernel)

lemma c662 : Certified 86 89 (cell 320008005120000) :=
  sliceA (angGrid 672) c660 c661 (by decide +kernel)

lemma c663 : Certified 86 89 (cell 320008010240000) :=
  sliceR (reGrid 1024) c662 batch169.d (by decide +kernel)

lemma c664 : Certified 86 89 (cell 320008020480000) :=
  sliceR (reGrid 2048) c663 batch170.a (by decide +kernel)

lemma c665 : Certified 86 89 (cell 680025605120000) :=
  sliceA (angGrid 1600) batch170.b batch170.c (by decide +kernel)

lemma c666 : Certified 86 89 (cell 500025607681024) :=
  sliceA (angGrid 1312) batch170.d batch171.a (by decide +kernel)

lemma c667 : Certified 86 89 (cell 500025610241024) :=
  sliceR (reGrid 1536) c666 batch171.b (by decide +kernel)

lemma c668 : Certified 86 89 (cell 680040007681024) :=
  sliceA (angGrid 1888) batch171.c batch171.d (by decide +kernel)

lemma c669 : Certified 86 89 (cell 680040010241024) :=
  sliceR (reGrid 1536) c668 batch172.a (by decide +kernel)

lemma c670 : Certified 86 89 (cell 680025610241024) :=
  sliceA (angGrid 1600) c667 c669 (by decide +kernel)

lemma c671 : Certified 86 89 (cell 680025610240000) :=
  sliceR (reGrid 1024) c665 c670 (by decide +kernel)

lemma c672 : Certified 86 89 (cell 680025620480000) :=
  sliceR (reGrid 2048) c671 batch172.b (by decide +kernel)

lemma c673 : Certified 86 89 (cell 680008020480000) :=
  sliceA (angGrid 1024) c664 c672 (by decide +kernel)

lemma c674 : Certified 86 89 (cell 680000020480000) :=
  sliceA (angGrid 320) c657 c673 (by decide +kernel)

lemma c675 : Certified 86 89 (cell 980054410240000) :=
  sliceR (reGrid 1024) batch172.c batch172.d (by decide +kernel)

lemma c676 : Certified 86 89 (cell 1280054410240000) :=
  sliceA (angGrid 3136) c675 batch173.a (by decide +kernel)

lemma c677 : Certified 86 89 (cell 1280054420480000) :=
  sliceR (reGrid 2048) c676 batch173.b (by decide +kernel)

lemma c678 : Certified 86 89 (cell 2000102410240000) :=
  sliceA (angGrid 5248) batch173.c batch173.d (by decide +kernel)

lemma c679 : Certified 86 89 (cell 2000102420480000) :=
  sliceR (reGrid 2048) c678 batch174.a (by decide +kernel)

lemma c680 : Certified 86 89 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c677 c679 (by decide +kernel)

lemma c681 : Certified 86 89 (cell 3000160020480000) :=
  sliceA (angGrid 8000) batch174.b batch174.c (by decide +kernel)

lemma c682 : Certified 86 89 (cell 3840160020480000) :=
  sliceA (angGrid 9600) c681 batch174.d (by decide +kernel)

lemma c683 : Certified 86 89 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c680 c682 (by decide +kernel)

lemma c684 : Certified 86 89 window :=
  sliceA (angGrid 2176) c674 c683 (by decide +kernel)

lemma c685 : Certified 90 99 (cell 6250000160000) :=
  sliceR (reGrid 16) batch175.a batch175.b (by decide +kernel)

lemma c686 : Certified 90 99 (cell 12500000160000) :=
  sliceA (angGrid 20) c685 batch175.c (by decide +kernel)

lemma c687 : Certified 90 99 (cell 12500000320000) :=
  sliceR (reGrid 32) c686 batch175.d (by decide +kernel)

lemma c688 : Certified 90 99 (cell 25000000320000) :=
  sliceA (angGrid 40) c687 batch176.a (by decide +kernel)

lemma c689 : Certified 90 99 (cell 25000000640000) :=
  sliceR (reGrid 64) c688 batch176.b (by decide +kernel)

lemma c690 : Certified 90 99 (cell 50000000640000) :=
  sliceA (angGrid 80) c689 batch176.c (by decide +kernel)

lemma c691 : Certified 90 99 (cell 25000001280128) :=
  sliceR (reGrid 192) batch176.d batch177.a (by decide +kernel)

lemma c692 : Certified 90 99 (cell 50000001280128) :=
  sliceA (angGrid 80) c691 batch177.b (by decide +kernel)

lemma c693 : Certified 90 99 (cell 50000001280000) :=
  sliceR (reGrid 128) c690 c692 (by decide +kernel)

lemma c694 : Certified 90 99 (cell 100004001280000) :=
  sliceR (reGrid 128) batch177.c batch177.d (by decide +kernel)

lemma c695 : Certified 90 99 (cell 100000001280000) :=
  sliceA (angGrid 160) c693 c694 (by decide +kernel)

lemma c696 : Certified 90 99 (cell 25000001920256) :=
  sliceR (reGrid 320) batch178.a batch178.b (by decide +kernel)

lemma c697 : Certified 90 99 (cell 50000001920256) :=
  sliceA (angGrid 80) c696 batch178.c (by decide +kernel)

lemma c698 : Certified 90 99 (cell 12500002240384) :=
  sliceR (reGrid 416) batch178.d batch179.a (by decide +kernel)

lemma c699 : Certified 90 99 (cell 25000002240384) :=
  sliceA (angGrid 40) c698 batch179.b (by decide +kernel)

lemma c700 : Certified 90 99 (cell 25000002560448) :=
  sliceA (angGrid 40) batch179.c batch179.d (by decide +kernel)

lemma c701 : Certified 90 99 (cell 25000002560384) :=
  sliceR (reGrid 448) c699 c700 (by decide +kernel)

lemma c702 : Certified 90 99 (cell 50000002560384) :=
  sliceA (angGrid 80) c701 batch180.a (by decide +kernel)

lemma c703 : Certified 90 99 (cell 50000002560256) :=
  sliceR (reGrid 384) c697 c702 (by decide +kernel)

lemma c704 : Certified 90 99 (cell 100000002560256) :=
  sliceA (angGrid 160) c703 batch180.b (by decide +kernel)

lemma c705 : Certified 90 99 (cell 100000002560000) :=
  sliceR (reGrid 256) c695 c704 (by decide +kernel)

lemma c706 : Certified 90 99 (cell 25000002880512) :=
  sliceA (angGrid 40) batch180.c batch180.d (by decide +kernel)

lemma c707 : Certified 90 99 (cell 25000003200576) :=
  sliceA (angGrid 40) batch181.a batch181.b (by decide +kernel)

lemma c708 : Certified 90 99 (cell 25000003200512) :=
  sliceR (reGrid 576) c706 c707 (by decide +kernel)

lemma c709 : Certified 90 99 (cell 50000003200512) :=
  sliceA (angGrid 80) c708 batch181.c (by decide +kernel)

lemma c710 : Certified 90 99 (cell 25000003840640) :=
  sliceR (reGrid 704) batch181.d batch182.a (by decide +kernel)

lemma c711 : Certified 90 99 (cell 50000003840640) :=
  sliceA (angGrid 80) c710 batch182.b (by decide +kernel)

lemma c712 : Certified 90 99 (cell 50000003840512) :=
  sliceR (reGrid 640) c709 c711 (by decide +kernel)

lemma c713 : Certified 90 99 (cell 100000003840512) :=
  sliceA (angGrid 160) c712 batch182.c (by decide +kernel)

lemma c714 : Certified 90 99 (cell 100000005120768) :=
  sliceA (angGrid 160) batch182.d batch183.a (by decide +kernel)

lemma c715 : Certified 90 99 (cell 100000005120512) :=
  sliceR (reGrid 768) c713 c714 (by decide +kernel)

lemma c716 : Certified 90 99 (cell 100000005120000) :=
  sliceR (reGrid 512) c705 c715 (by decide +kernel)

lemma c717 : Certified 90 99 (cell 100000010240000) :=
  sliceR (reGrid 1024) c716 batch183.b (by decide +kernel)

lemma c718 : Certified 90 99 (cell 100000020480000) :=
  sliceR (reGrid 2048) c717 batch183.c (by decide +kernel)

lemma c719 : Certified 90 99 (cell 155008002560000) :=
  sliceR (reGrid 256) batch183.d batch184.a (by decide +kernel)

lemma c720 : Certified 90 99 (cell 210008002560000) :=
  sliceA (angGrid 496) c719 batch184.b (by decide +kernel)

lemma c721 : Certified 90 99 (cell 210008005120000) :=
  sliceR (reGrid 512) c720 batch184.c (by decide +kernel)

lemma c722 : Certified 90 99 (cell 320016805120000) :=
  sliceR (reGrid 512) batch184.d batch185.a (by decide +kernel)

lemma c723 : Certified 90 99 (cell 320008005120000) :=
  sliceA (angGrid 672) c721 c722 (by decide +kernel)

lemma c724 : Certified 90 99 (cell 320008010241024) :=
  sliceA (angGrid 672) batch185.b batch185.c (by decide +kernel)

lemma c725 : Certified 90 99 (cell 320008010240000) :=
  sliceR (reGrid 1024) c723 c724 (by decide +kernel)

lemma c726 : Certified 90 99 (cell 320008020480000) :=
  sliceR (reGrid 2048) c725 batch185.d (by decide +kernel)

lemma c727 : Certified 90 99 (cell 500032805120768) :=
  sliceA (angGrid 1456) batch186.d batch187.a (by decide +kernel)

lemma c728 : Certified 90 99 (cell 500032805120512) :=
  sliceR (reGrid 768) batch186.c c727 (by decide +kernel)

lemma c729 : Certified 90 99 (cell 500025605120512) :=
  sliceA (angGrid 1312) batch186.b c728 (by decide +kernel)

lemma c730 : Certified 90 99 (cell 500025605120000) :=
  sliceR (reGrid 512) batch186.a c729 (by decide +kernel)

lemma c731 : Certified 90 99 (cell 590040005120768) :=
  sliceA (angGrid 1744) batch187.d batch188.a (by decide +kernel)

lemma c732 : Certified 90 99 (cell 590040005120512) :=
  sliceR (reGrid 768) batch187.c c731 (by decide +kernel)

lemma c733 : Certified 90 99 (cell 680040005120512) :=
  sliceA (angGrid 1888) c732 batch188.b (by decide +kernel)

lemma c734 : Certified 90 99 (cell 680040005120000) :=
  sliceR (reGrid 512) batch187.b c733 (by decide +kernel)

lemma c735 : Certified 90 99 (cell 680025605120000) :=
  sliceA (angGrid 1600) c730 c734 (by decide +kernel)

lemma c736 : Certified 90 99 (cell 410025606401024) :=
  sliceA (angGrid 1168) batch188.c batch188.d (by decide +kernel)

lemma c737 : Certified 90 99 (cell 410025607681024) :=
  sliceR (reGrid 1280) c736 batch189.a (by decide +kernel)

lemma c738 : Certified 90 99 (cell 500032806401024) :=
  sliceA (angGrid 1456) batch189.b batch189.c (by decide +kernel)

lemma c739 : Certified 90 99 (cell 500032807681024) :=
  sliceR (reGrid 1280) c738 batch189.d (by decide +kernel)

lemma c740 : Certified 90 99 (cell 500025607681024) :=
  sliceA (angGrid 1312) c737 c739 (by decide +kernel)

lemma c741 : Certified 90 99 (cell 500025610241536) :=
  sliceA (angGrid 1312) batch190.a batch190.b (by decide +kernel)

lemma c742 : Certified 90 99 (cell 500025610241024) :=
  sliceR (reGrid 1536) c740 c741 (by decide +kernel)

lemma c743 : Certified 90 99 (cell 590040006401024) :=
  sliceA (angGrid 1744) batch190.c batch190.d (by decide +kernel)

lemma c744 : Certified 90 99 (cell 590040007681024) :=
  sliceR (reGrid 1280) c743 batch191.a (by decide +kernel)

lemma c745 : Certified 90 99 (cell 680040007681024) :=
  sliceA (angGrid 1888) c744 batch191.b (by decide +kernel)

lemma c746 : Certified 90 99 (cell 680040010241024) :=
  sliceR (reGrid 1536) c745 batch191.c (by decide +kernel)

lemma c747 : Certified 90 99 (cell 680025610241024) :=
  sliceA (angGrid 1600) c742 c746 (by decide +kernel)

lemma c748 : Certified 90 99 (cell 680025610240000) :=
  sliceR (reGrid 1024) c735 c747 (by decide +kernel)

lemma c749 : Certified 90 99 (cell 680025615362048) :=
  sliceA (angGrid 1600) batch191.d batch192.a (by decide +kernel)

lemma c750 : Certified 90 99 (cell 680025620482048) :=
  sliceR (reGrid 3072) c749 batch192.b (by decide +kernel)

lemma c751 : Certified 90 99 (cell 680025620480000) :=
  sliceR (reGrid 2048) c748 c750 (by decide +kernel)

lemma c752 : Certified 90 99 (cell 680008020480000) :=
  sliceA (angGrid 1024) c726 c751 (by decide +kernel)

lemma c753 : Certified 90 99 (cell 680000020480000) :=
  sliceA (angGrid 320) c718 c752 (by decide +kernel)

lemma c754 : Certified 90 99 (cell 980054405120000) :=
  sliceA (angGrid 2656) batch192.c batch192.d (by decide +kernel)

lemma c755 : Certified 90 99 (cell 980054410241024) :=
  sliceA (angGrid 2656) batch193.a batch193.b (by decide +kernel)

lemma c756 : Certified 90 99 (cell 980054410240000) :=
  sliceR (reGrid 1024) c754 c755 (by decide +kernel)

lemma c757 : Certified 90 99 (cell 1280078410240000) :=
  sliceR (reGrid 1024) batch193.c batch193.d (by decide +kernel)

lemma c758 : Certified 90 99 (cell 1280054410240000) :=
  sliceA (angGrid 3136) c756 c757 (by decide +kernel)

lemma c759 : Certified 90 99 (cell 1280054420482048) :=
  sliceA (angGrid 3136) batch194.a batch194.b (by decide +kernel)

lemma c760 : Certified 90 99 (cell 1280054420480000) :=
  sliceR (reGrid 2048) c758 c759 (by decide +kernel)

lemma c761 : Certified 90 99 (cell 2000102410240000) :=
  sliceA (angGrid 5248) batch194.c batch194.d (by decide +kernel)

lemma c762 : Certified 90 99 (cell 2000102420480000) :=
  sliceR (reGrid 2048) c761 batch195.a (by decide +kernel)

lemma c763 : Certified 90 99 (cell 2000054420480000) :=
  sliceA (angGrid 4096) c760 c762 (by decide +kernel)

lemma c764 : Certified 90 99 (cell 3000160020480000) :=
  sliceA (angGrid 8000) batch195.b batch195.c (by decide +kernel)

lemma c765 : Certified 90 99 (cell 3840160020480000) :=
  sliceA (angGrid 9600) c764 batch195.d (by decide +kernel)

lemma c766 : Certified 90 99 (cell 3840054420480000) :=
  sliceA (angGrid 6400) c763 c765 (by decide +kernel)

lemma c767 : Certified 90 99 window :=
  sliceA (angGrid 2176) c753 c766 (by decide +kernel)

lemma band8_11 : Certified 8 11 window :=
  cutDegree 9 (by decide) c160 c208

lemma band12_16 : Certified 12 16 window :=
  cutDegree 13 (by decide) c242 c278

lemma band8_16 : Certified 8 16 window :=
  cutDegree 11 (by decide) band8_11 band12_16

lemma band17_23 : Certified 17 23 window :=
  cutDegree 19 (by decide) c309 c340

lemma band24_34 : Certified 24 34 window :=
  cutDegree 28 (by decide) c372 c404

lemma band17_34 : Certified 17 34 window :=
  cutDegree 23 (by decide) band17_23 band24_34

lemma band8_34 : Certified 8 34 window :=
  cutDegree 16 (by decide) band8_16 band17_34

lemma band35_49 : Certified 35 49 window :=
  cutDegree 41 (by decide) c434 c466

lemma band50_68 : Certified 50 68 window :=
  cutDegree 58 (by decide) c504 c544

lemma band35_68 : Certified 35 68 window :=
  cutDegree 49 (by decide) band35_49 band50_68

lemma band69_85 : Certified 69 85 window :=
  cutDegree 77 (by decide) c587 c637

lemma band86_99 : Certified 86 99 window :=
  cutDegree 89 (by decide) c684 c767

lemma band69_99 : Certified 69 99 window :=
  cutDegree 85 (by decide) band69_85 band86_99

lemma band35_99 : Certified 35 99 window :=
  cutDegree 68 (by decide) band35_68 band69_99

lemma band8_99 : Certified 8 99 window :=
  cutDegree 34 (by decide) band8_34 band35_99

theorem allWindows : Certified 8 99 window := band8_99

end Tang.CurveData

open Polynomial
namespace Tang

theorem finiteFinishCurve {n : ℕ} {p : ℂ[X]} {F g : ℂ → ℂ} (S : Spin n p F g)
    (hi : n ≤ 99) (k : 1/10^7 < kappa n g) : False :=
  Domain.finish S hi k CurveData.allWindows

end Tang
end
