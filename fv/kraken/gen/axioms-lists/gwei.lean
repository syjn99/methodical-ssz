import Prysm.Gwei.GeneratedDecodeAccept
import Prysm.Gwei.DecodeAcceptFunctionSpec
import Prysm.Gwei.WitnessGeneratedDecodeAccept
import Prysm.Gwei.DecodeRejectSize
import Prysm.Gwei.WitnessDecodeRejectSize
import Prysm.Gwei.DecodeSpec

/-! Hand list of the `Gwei` declarations for `gen/checks/axioms_gate.py`.
Each name must be in the declaration dump and use only the standard axioms. -/

#print axioms Prysm.Gwei.Decode.generated_accept
#print axioms Prysm.Gwei.Decode.generated_accept_kind
#print axioms Prysm.Gwei.Decode.accept_function_spec_holds
#print axioms Prysm.Gwei.Witness.GeneratedDecodeAccept.witness_mem
#print axioms Prysm.Gwei.Witness.GeneratedDecodeAccept.runs
#print axioms Prysm.Gwei.Witness.GeneratedDecodeAccept.runs_function_spec
#print axioms Prysm.Gwei.Decode.reject_size
#print axioms Prysm.Gwei.Witness.DecodeRejectSize.runs
#print axioms Prysm.Gwei.Witness.DecodeRejectSize.InputLength9.runs_length_9
#print axioms Prysm.Gwei.Witness.DecodeRejectSize.InputLength300.runs_length_300
#print axioms Prysm.Gwei.Decode.accept_spec
#print axioms Prysm.Gwei.Decode.reject_size_spec
#print axioms Prysm.Gwei.Decode.reject_complete
