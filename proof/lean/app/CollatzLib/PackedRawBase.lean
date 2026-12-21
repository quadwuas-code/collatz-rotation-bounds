import CollatzLib.PackedBaseOne
import CollatzLib.PackedBasePage0
import CollatzLib.PackedBasePage1
import CollatzLib.PackedBasePage2
import CollatzLib.PackedBasePage3
namespace CollatzLib.CycleShape.Packed
theorem baseThrough2:SmallOne (2^2):=base_step basePage1 min_basis
theorem baseThrough3:SmallOne (2^3):=base_step basePage2 baseThrough2
theorem baseThrough4:SmallOne (2^4):=base_step basePage3 baseThrough3
theorem baseThrough5:SmallOne (2^5):=base_step basePage4 baseThrough4
theorem baseThrough6:SmallOne (2^6):=base_step basePage5 baseThrough5
theorem baseThrough7:SmallOne (2^7):=base_step basePage6 baseThrough6
theorem baseThrough8:SmallOne (2^8):=base_step basePage7 baseThrough7
theorem baseThrough9:SmallOne (2^9):=base_step basePage8 baseThrough8
theorem baseThrough10:SmallOne (2^10):=base_step basePage9 baseThrough9
theorem baseThrough11:SmallOne (2^11):=base_step basePage10 baseThrough10
theorem baseThrough12:SmallOne (2^12):=base_step basePage11 baseThrough11
theorem baseThrough13:SmallOne (2^13):=base_step basePage12 baseThrough12
theorem baseThrough14:SmallOne (2^14):=base_step basePage13 baseThrough13
theorem baseThrough15:SmallOne (2^15):=base_step basePage14 baseThrough14
theorem baseThrough16:SmallOne (2^16):=base_step basePage15 baseThrough15
theorem baseThrough17:SmallOne (2^17):=base_step basePage16 baseThrough16
theorem packed_basin131072:PureRawBasin 131072:=freeze_small_one baseThrough17
end CollatzLib.CycleShape.Packed
