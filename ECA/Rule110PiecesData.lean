module

/-!
# Certificates by pieces at rule `110`: the data
([RuleSpace] §4)

For each of the sixteen nonzero seeds of diameter at most five, read from cell `0`:
the step, the background words as a length and a number, the cores as a first cell,
a length and a number, and the pairs of a period and a shift, one per core. The bit
`i` of a number is the cell `i` of its word; a background word of length `q` is read
at the cell `x` at its bit `x mod q`. Data only; the module that decides it states
what it certifies.
-/

@[expose] public section

namespace ECA

/-- The certificate by pieces of rule `110` from the seed `1`. -/
def rule110PiecesSeed1 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (8000,
    [(1, 0x0),
     (160, 0xB23EC8EE3EFB23EC8FB2EC8E3EC8FB23EEFB2C8F),
     (160, 0x7D91F647D91F647D91F647D91C7D91F647D91F64),
     (1, 0x0)],
    [(-8000, 51, 0x768F99CB5F6FF),
     (-518, 0, 0x0),
     (0, 1, 0x1)],
    [(32, 32), (213, 18), (240, 0)])

/-- The certificate by pieces of rule `110` from the seed `11`. -/
def rule110PiecesSeed11 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (8000,
    [(1, 0x0),
     (160, 0xF647D976471F647D91F77D9647D91F64771F7D91),
     (160, 0x8FB23EC8FB23EC8FB23EC8FB2C8FB23EC8FB23EC),
     (1, 0x0)],
    [(-8000, 52, 0x3F91BADFE3F03),
     (-517, 0, 0x0),
     (0, 2, 0x3)],
    [(32, 32), (213, 18), (240, 0)])

/-- The certificate by pieces of rule `110` from the seed `101`. -/
def rule110PiecesSeed101 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (1000,
    [(1, 0x0),
     (160, 0x1F65D91C7D91F647DDF6591F647D91DC7DF647D9),
     (1, 0x0)],
    [(-1000, 49, 0xE7D88C73B26B),
     (1, 2, 0x3)],
    [(32, 32), (80, 0)])

/-- The certificate by pieces of rule `110` from the seed `111`. -/
def rule110PiecesSeed111 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (8000,
    [(1, 0x0),
     (160, 0x3EC8FBBECB23EC8FB23B8FBEC8FB23ECBB238FB2),
     (160, 0x91F647D91F647D91F647D91F7D91F647D91F647D),
     (1, 0x0)],
    [(-8000, 52, 0x41B3DFE064307),
     (-517, 2, 0x0),
     (3, 0, 0x0)],
    [(32, 32), (213, 18), (240, 0)])

/-- The certificate by pieces of rule `110` from the seed `1001`. -/
def rule110PiecesSeed1001 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (2500,
    [(1, 0x0),
     (32, 0x647C675F),
     (14, 0x7D9),
     (14, 0x2C8F),
     (1, 0x0)],
    [(-2500, 373, 0xECB23EC8FB3F1E8FE5F7EFE5BFBCEF7D9C69BEC8FE9F7D00061C7FFDFE064307 +
          0x17C611F6591F5F10FB23EDDC7D93CE * 2 ^ 256),
     (-1199, 0, 0x0),
     (-610, 7, 0x46),
     (4, 0, 0x0)],
    [(64, 64), (4, 2), (30, 8), (7, 0)])

/-- The certificate by pieces of rule `110` from the seed `1011`. -/
def rule110PiecesSeed1011 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (8000,
    [(1, 0x0),
     (160, 0x47D91DC7DF647D91F65D91C7D91F647DDF6591F6),
     (160, 0xB23EC8FB23EC8FB23EC8FB238FB23EC8FB23EC8F),
     (1, 0x0)],
    [(-8000, 54, 0x3C3F4E060EC70B),
     (-517, 3, 0x0),
     (4, 0, 0x0)],
    [(32, 32), (213, 18), (240, 0)])

/-- The certificate by pieces of rule `110` from the seed `1101`. -/
def rule110PiecesSeed1101 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (8000,
    [(1, 0x0),
     (160, 0x47D91DC7DF647D91F65D91C7D91F647DDF6591F6),
     (160, 0xB23EC8FB23EC8FB23EC8FB238FB23EC8FB23EC8F),
     (1, 0x0)],
    [(-8000, 54, 0x3C3F4E060EC70B),
     (-517, 3, 0x0),
     (4, 0, 0x0)],
    [(32, 32), (213, 18), (240, 0)])

/-- The certificate by pieces of rule `110` from the seed `1111`. -/
def rule110PiecesSeed1111 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (1000,
    [(1, 0x0),
     (160, 0x23EEFB2C8FB23EC8EE3EFB23EC8FB2EC8E3EC8FB),
     (1, 0x0)],
    [(-1000, 51, 0x768F99CB5F6FF),
     (4, 0, 0x0)],
    [(32, 32), (80, 0)])

/-- The certificate by pieces of rule `110` from the seed `10001`. -/
def rule110PiecesSeed10001 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (8000,
    [(1, 0x0),
     (160, 0xB23EC8EE3EFB23EC8FB2EC8E3EC8FB23EEFB2C8F),
     (160, 0x7D91F647D91F647D91F647D91C7D91F647D91F64),
     (1, 0x0)],
    [(-8000, 51, 0x768F99CB5F6FF),
     (-533, 4, 0x1),
     (3, 2, 0x3)],
    [(32, 32), (213, 18), (240, 0)])

/-- The certificate by pieces of rule `110` from the seed `10011`. -/
def rule110PiecesSeed10011 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (8000,
    [(1, 0x0),
     (160, 0x3EC8FBBECB23EC8FB23B8FBEC8FB23ECBB238FB2),
     (160, 0x91F647D91F647D91F647D91F7D91F647D91F647D),
     (1, 0x0)],
    [(-8000, 52, 0x41B3DFE064307),
     (-522, 5, 0x3),
     (5, 0, 0x0)],
    [(32, 32), (213, 18), (240, 0)])

/-- The certificate by pieces of rule `110` from the seed `10101`. -/
def rule110PiecesSeed10101 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (2500,
    [(1, 0x0),
     (32, 0xEC8CEBE3),
     (14, 0x8FB),
     (14, 0x3D91),
     (1, 0x0)],
    [(-2500, 374, 0x7DF647D91F4327906E38706FC1CD738FACFBC7D907A38F000E2C800E060EC70B +
          0x38CE323EFB23E3311F647EEC8FB4D7 * 2 ^ 256),
     (-1198, 0, 0x0),
     (-610, 9, 0xCE),
     (5, 0, 0x0)],
    [(64, 64), (4, 2), (30, 8), (7, 0)])

/-- The certificate by pieces of rule `110` from the seed `10111`. -/
def rule110PiecesSeed10111 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (4500,
    [(1, 0x0),
     (32, 0xE3EC8CEB),
     (14, 0x3B23),
     (14, 0x3D91),
     (14, 0x3B23),
     (1, 0x0)],
    [(-4500, 350, 0xF647D8B8FACFFCBD1C7D918FE72C87C621C7C02DC2D6E3F0E187080E060EC70B +
          0x3B23E5F71F4323EC8FF77D91 * 2 ^ 256),
     (-2198, 0, 0x0),
     (-1201, 10, 0xE1),
     (-554, 8, 0x23),
     (-34, 39, 0x647D91F646)],
    [(64, 64), (4, 2), (15, 4), (36, 4), (7, 0)])

/-- The certificate by pieces of rule `110` from the seed `11001`. -/
def rule110PiecesSeed11001 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (1000,
    [(1, 0x0),
     (160, 0x64771F7D91F647D976471F647D91F77D9647D91F),
     (1, 0x0)],
    [(-1000, 52, 0x3F91BADFE3F03),
     (5, 0, 0x0)],
    [(32, 32), (80, 0)])

/-- The certificate by pieces of rule `110` from the seed `11011`. -/
def rule110PiecesSeed11011 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (2500,
    [(1, 0x0),
     (32, 0xEC8CEBE3),
     (14, 0x8FB),
     (14, 0x3D91),
     (1, 0x0)],
    [(-2500, 374, 0x7DF647D91F4327906E38706FC1CD738FACFBC7D907A38F000E2C800E060EC70B +
          0x38CE323EFB23E3311F647EEC8FB4D7 * 2 ^ 256),
     (-1198, 0, 0x0),
     (-610, 9, 0xCE),
     (5, 0, 0x0)],
    [(64, 64), (4, 2), (30, 8), (7, 0)])

/-- The certificate by pieces of rule `110` from the seed `11101`. -/
def rule110PiecesSeed11101 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (8000,
    [(1, 0x0),
     (160, 0x3EC8FBBECB23EC8FB23B8FBEC8FB23ECBB238FB2),
     (160, 0x91F647D91F647D91F647D91F7D91F647D91F647D),
     (1, 0x0)],
    [(-8000, 52, 0x41B3DFE064307),
     (-522, 5, 0x3),
     (5, 0, 0x0)],
    [(32, 32), (213, 18), (240, 0)])

/-- The certificate by pieces of rule `110` from the seed `11111`. -/
def rule110PiecesSeed11111 :
    Nat × List (Nat × Nat) × List (Int × Nat × Nat) × List (Nat × Nat) :=
  (8000,
    [(1, 0x0),
     (160, 0xC8FB2EC8E3EC8FB23EEFB2C8FB23EC8EE3EFB23E),
     (160, 0xF647D91F647D91F647D91F6591F647D91F647D91),
     (1, 0x0)],
    [(-8000, 55, 0x4C43D60E17CB1F),
     (-517, 4, 0x1),
     (5, 0, 0x0)],
    [(32, 32), (213, 18), (240, 0)])

end ECA
