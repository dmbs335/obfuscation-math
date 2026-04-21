import ObfuscationMath.Applied.Packing.MultiStageDumpCertification

namespace ObfuscationMath.Examples.MultiStageDumpCertification

open ObfuscationMath.Applied.Packing.MultiStageUnpacker
open ObfuscationMath.Applied.Packing.MultiStageDumpCertification

example :
    ¬ certifiedDumpPoint MultiPackedState.stage1OEP :=
  stage1OEP_is_not_certified_dump_point

example :
    certifiedDumpPoint MultiPackedState.finalOEP :=
  finalOEP_is_certified_dump_point

example :
    certifiedDumpPoint MultiPackedState.finalOEP :=
  full_reveal_prefix_detects_certified_dump_point

example :
    ¬ revealStableFrom MultiPackedState.stage1OEP :=
  stage1OEP_is_not_reveal_stable

end ObfuscationMath.Examples.MultiStageDumpCertification
