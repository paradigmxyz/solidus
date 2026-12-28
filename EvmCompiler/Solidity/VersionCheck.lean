import EvmCompiler.Assembly.Compact
import EvmCompiler.Solidus.Version

/-!
# Checking the EVM version

The compiler refuses to return a program with an instruction that the version in
its input does not have. The check is not part of the claim: `RunsOnVersion.lean`
ties it to the frozen `RunsOn`.
-/

namespace EvmCompiler
namespace Solidity

/-- Every instruction of the compiled program is one that `version` has. -/
def programHas (version : Yul.SolcValidation.EvmVersion)
    (program : Assembly.Compact.Program) : Bool :=
  program.code.all fun located =>
    match located.instr.decoded? with
    | some decoded => Solidus.hasInstruction version decoded.1
    | none => false

end Solidity
end EvmCompiler
