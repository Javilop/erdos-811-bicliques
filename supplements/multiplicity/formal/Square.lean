module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Tactic.Ring

/-! A symmetric square of order twelve. Digits are packed from the low end.
The second array contains 67 symmetries, with the point permutation
in the low twelve digits and the colour permutation above it. -/
@[expose] public section

namespace K34
set_option autoImplicit false
abbrev G := Fin 12
abbrev Sym := Fin 67

def line : ℕ → ℕ
  | 0 => 0x6895ba714203
  | 1 => 0x974ba6258130
  | 2 => 0x857a4b690312
  | 3 => 0xab5261973084
  | 4 => 0xb6a420837951
  | 5 => 0x4ab015389627
  | 6 => 0x248973501b6a
  | 7 => 0x5908371264ab
  | 8 => 0x716389042ab5
  | 9 => 0x123608ba5749
  | 10 => 0x032194a6b578
  | 11 => 0x3017524ba896
  | _ => 0

def digit (r k : ℕ) : G := Fin.ofNat 12 ((r >>> (4*k)) &&& 15)

def L (i j : G) : G := digit (line i.val) j.val

theorem swap : ∀ i j, L i j = L j i := by decide +kernel
theorem diag : ∀ i, L i i = 3 := by decide +kernel

set_option maxHeartbeats 8000000 in
theorem latin : ∀ i c, ∃ j, ∀ k, L i k = c ↔ k = j := by decide +kernel

def data : ℕ → ℕ
  | 0 => 0xba9876543210ba9876543210
  | 1 => 0x6a527b913840854b67a92301
  | 2 => 0xba79846530219ba687354021
  | 3 => 0x9a14562037b86925b7480a31
  | 4 => 0x572a6b49310887594a60b231
  | 5 => 0xb2a109763458b27a85046931
  | 6 => 0x806a429b3751576b30948a21
  | 7 => 0x0472951b3a6845a209b68731
  | 8 => 0x26a75b0439818a7056439b21
  | 9 => 0x5906b8723a41360a4b895721
  | 10 => 0x479025a836b140b79a583621
  | 11 => 0x6147b0a532980a97628b4531
  | 12 => 0xba9876543210ba9876543210
  | 13 => 0x5a419b803762743a869b1520
  | 14 => 0x978ab6153402b6a495718320
  | 15 => 0x68a4057b31928365ba197420
  | 16 => 0x725a618b3940468a52b37910
  | 17 => 0x017859463ab29a531487b620
  | 18 => 0x15a94b26387079624835ba10
  | 19 => 0x4825b7913a6058293a7b4610
  | 20 => 0x698214a735b032a6b9475810
  | 21 => 0xb41760a93852154673b89a20
  | 22 => 0x78b9a6423051b9735a682140
  | 23 => 0x491a5b683027764b3982a150
  | 24 => 0x6a7521b930844857b62a9130
  | 25 => 0x1268947530ab3ab542968170
  | 26 => 0x046a85b1327986b713a54290
  | 27 => 0x9154ab0732867381946a52b0
  | 28 => 0x5807196a324b951b8a436270
  | 29 => 0xb542871a3096523478a961b0
  | 30 => 0x67b1409832a51479b536a280
  | 31 => 0xa4951b723608789563412ba0
  | 32 => 0x981624503b7a3b489a251760
  | 33 => 0x82b457a036195376a2841b90
  | 34 => 0x2567a19034b845b9286713a0
  | 35 => 0xa97b86203145b75269a31480
  | 36 => 0x8a06451239b78b14a6372950
  | 37 => 0x175089a23b64918645ab2730
  | 38 => 0x416b7082359a17ba34592860
  | 39 => 0x758109b4362a94a758123b60
  | 40 => 0xa04865973b218a3961b25740
  | 41 => 0x2b584769310a5a8b27319460
  | 42 => 0x8ba796013524b561a7924830
  | 43 => 0x812964ba37053927a4b16580
  | 44 => 0x56a271483b0942638b51a790
  | 45 => 0x1674b05a392813584b7269a0
  | 46 => 0x42970a163b856594321ab780
  | 47 => 0x07492a6b3518693b152478a0
  | 48 => 0x548b270639a157a18326b940
  | 49 => 0x1a2b08673459a72b46185390
  | 50 => 0xb1a028953647a16974238b50
  | 51 => 0xb956024137a82b83791645a0
  | 52 => 0x20ba18563794a6782149b530
  | 53 => 0x8015792b34a69842a15673b0
  | 54 => 0xa201b8493576a413627598b0
  | 55 => 0x90724a81365b625a91384b70
  | 56 => 0x5069b2a4318729b6817a3450
  | 57 => 0x2691840b3a5734912ba87650
  | 58 => 0x29047ab538616317295b8a40
  | 59 => 0x0b12a8743965a245176b3980
  | 60 => 0x06b59217384a28741b935a60
  | 61 => 0xa7265104389b4b2165893a70
  | 62 => 0x4680a529371b81a23b649570
  | 63 => 0x7b4610253a891b32574a8690
  | 64 => 0x74209a5831b661285397a4b0
  | 65 => 0x950b62783a14271598b4a630
  | 66 => 0x6b90528a3471219ab7856340
  | _ => 0

def f (t : Sym) (i : G) := digit (data t.val) i.val
def g (t : Sym) (i : G) := digit (data t.val) (i.val+12)

def small (x : G) := x = 0 ∨ x = 1 ∨ x = 2
instance (x : G) : Decidable (small x) := inferInstanceAs (Decidable (_ ∨ _ ∨ _))

set_option maxHeartbeats 200000000 in
theorem relabel : ∀ t i j, L (f t i) (f t j) = g t (L i j) := by decide +kernel
set_option maxHeartbeats 200000000 in
theorem surj : ∀ t c, ∃ u, g t u = c := by decide +kernel

theorem start : ∀ i, ∃ t, f t i = 0 := by decide +kernel

set_option maxHeartbeats 50000000 in
theorem finish : ∀ i j, ∃ t, f t 0 = 0 ∧ small (f t i) ∧ small (f t j) := by
  decide +kernel

end K34
