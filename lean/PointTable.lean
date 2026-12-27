import PointChunk0
import PointChunk8
import PointChunk16
import PointChunk24
import PointChunk32
import PointChunk40
import PointChunk48
import PointChunk56
import PointChunk64
import PointChunk72
import PointChunk80
import PointChunk88
import PointChunk96
import PointChunk104
import PointChunk112
import PointChunk120
import PointChunk128
import PointChunk136
import PointChunk144
import PointChunk152
import PointChunk160
import PointChunk168
import PointChunk176
import PointChunk184
import PointChunk192
import PointChunk200
import PointChunk208
import PointChunk216
import PointChunk224
import PointChunk232
import PointChunk240
import PointChunk248
import PointChunk256
import PointChunk264
import PointChunk272
import PointChunk280
import PointChunk288
import PointChunk296
import PointChunk304
import PointChunk312
import PointChunk320
import PointChunk328
import PointChunk336
import PointChunk344
import PointChunk352
import PointChunk360
import PointChunk368
import PointChunk376
import PointChunk384
import PointChunk392
import PointChunk400
import PointChunk408
namespace Delay.Path.Decoded
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
def pointRows : Block point (win point 41230015 41235697) 0 #[(0,0),(0,0),(1000000000000,1000000000000),(0,0),(0,0),(0,0),(1000000000000,1000000000000),(0,0)] 413 #[(967195557308,967217331379),(967198710358,967214184155),(982582825044,982593195325),(962844869827,962862030550),(502491394913,502711615936),(502534834234,502668178770),(836737894690,836763944699),(461722129431,461856344156)] :=
  (join (join (join (join (join PointChunk0 (join PointChunk8 PointChunk16)) (join PointChunk24 (join PointChunk32 PointChunk40))) (join (join PointChunk48 (join PointChunk56 PointChunk64)) (join (join PointChunk72 PointChunk80) (join PointChunk88 PointChunk96)))) (join (join (join PointChunk104 (join PointChunk112 PointChunk120)) (join PointChunk128 (join PointChunk136 PointChunk144))) (join (join PointChunk152 (join PointChunk160 PointChunk168)) (join (join PointChunk176 PointChunk184) (join PointChunk192 PointChunk200))))) (join (join (join (join PointChunk208 (join PointChunk216 PointChunk224)) (join PointChunk232 (join PointChunk240 PointChunk248))) (join (join PointChunk256 (join PointChunk264 PointChunk272)) (join (join PointChunk280 PointChunk288) (join PointChunk296 PointChunk304)))) (join (join (join PointChunk312 (join PointChunk320 PointChunk328)) (join PointChunk336 (join PointChunk344 PointChunk352))) (join (join PointChunk360 (join PointChunk368 PointChunk376)) (join (join PointChunk384 PointChunk392) (join PointChunk400 PointChunk408))))))
theorem pointTable :
    point.valid = true ∧ pointRows.rows.length = 413 ∧
    accepts (slab point) (window point 41230015 41235697) point.initial pointRows.rows = true :=
  ⟨by decide +kernel, pointRows.size, accepted pointRows (by decide +kernel) (by decide) (by decide) (by decide)⟩
#print axioms pointTable
end Delay.Path.Decoded
