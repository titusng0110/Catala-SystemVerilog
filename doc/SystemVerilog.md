# SystemVerilog workflow

Start with a Catala source file. Compile it once to generate the hardware,
then verify the rules over a domain or run the circuit with specific inputs.

| Stage | Catala | Icarus Verilog | Verilator |
| --- | --- | --- | --- |
| [Compilation](#compilation) | `catala --systemverilog` translates the selected scopes into SystemVerilog and writes a SymbiYosys config. | `iverilog` compiles the generated SystemVerilog into a simulation file for `vvp`. | `verilator --binary` translates the generated SystemVerilog into C++ and builds a native simulation executable. |
| [Verification](#verification) | `catala proof` checks source-level obligations with Z3. Run `sby` to check the emitted circuit. | `vvp` can run checked cases with concrete inputs. | The Verilator executable can run the same checked cases. |
| [Interpretation and simulation](#interpretation-and-simulation) | `catala interpret` evaluates the Catala source using JSON inputs. | `vvp` evaluates the emitted circuit using port values passed as plusargs. | The Verilator executable evaluates the same circuit using the same plusargs. |

## Current restrictions

The backend emits combinational logic for a bounded fragment of Catala. Data
shapes and call targets must be known when the circuit is generated.

- **Lists.** Internal lists and list outputs must have a statically known
  length. List inputs are unsupported, including when nested inside another
  input. A branch that changes a list's length is rejected. Fixed-length
  construction, `map`, `fold`, concatenation, length, equality, and indexing
  with `List.nth_element` are supported. `filter`, `sort`, `find`, `reduce`,
  and `map2` lack lowerings.
- **Compound values.** Record and tuple equality compares each field in
  order. Enum equality compares the tags and the payload of the selected
  constructor. Ordering comparisons `<`, `<=`, `>`, and `>=` on compound
  values are unsupported.
- **Functions and modules.** Calls must be fully applied and statically
  resolved. Function-valued ports or fields, runtime dispatch, separate-module
  calls, abstract external types, and external implementations such as OCaml
  oracles are unsupported. `-W` can inline pure Catala dependencies. The
  backend directly implements selected standard-library date and list
  primitives.
- **Calendar operations.** Calendar arithmetic preserves Catala's month-end
  rounding rules. Duration division requires day-only operands. Comparisons
  between calendar units and days can fail when their order is ambiguous.
- **Runtime diagnostics.** A reached false assertion sets `fatal`. With
  `--no-fail-on-assert`, a false predicate leaves the result valid, while a
  failure evaluating the predicate still propagates. The circuit reports
  failures through the single `fatal` output.
- **Unsupported interfaces.** Tracing, Catala debug printing, runtime JSON
  decoding, and source-position values at ports are unsupported.

## Port encoding

Each selected scope has its own circuit module. Inputs use the `in_` prefix
and outputs use `out_`. Drive binary values and read results after the
combinational logic settles. Output values are valid when `fatal` is low.

| Catala type | SystemVerilog representation |
| --- | --- |
| Boolean | One bit. `0` is false and `1` is true. |
| Unit | One placeholder bit. Catala emits `0`. |
| Integer | Signed 128-bit input. Intermediate and output widths are derived from the circuit and can be wider. |
| Money | Same representation as integer, in cents. For example, $160.00 is `16000`. |
| Decimal | `catala_dec_t`, 256 bits. Bits `[255:128]` hold a signed 128-bit numerator. Bits `[127:0]` hold a positive unsigned 128-bit denominator. The value is an exact fraction and can be unreduced. |
| Date | `catala_date_t`, a signed 64-bit Unix timestamp in seconds at UTC midnight. Valid timestamps are divisible by 86,400. |
| Duration | `catala_duration_t`, 189 bits. Signed 63-bit years are in `[188:126]`, months in `[125:63]`, and days in `[62:0]`. |
| Record or tuple | Fields occupy consecutive bit ranges from least significant to most significant, in declaration order for records and position order for tuples. Each field uses its own type's encoding. |
| Enum | The tag occupies the most significant bits. For `N` constructors, its width is `max(1, ceil(log2(N)))`, and valid tags are `0` through `N - 1` in declaration order. From the least significant end, one payload slot per constructor follows the same order. Only the slot selected by the tag is interpreted. |
| Default-valued input | The most significant bit is the presence flag. `1` means the lower bits contain a value, and `0` means the value is absent. |
| Fixed-length list output | Equal-width element slots are packed from least significant to most significant, starting with index zero. An empty output list uses one placeholder bit. |

Use the widths in the emitted module when connecting ports or packing values.
Dates represent whole days within the signed 64-bit timestamp range. At the
circuit boundary, an off-midnight date or a zero decimal denominator in an
active input sets `fatal`. Absent defaults and inactive enum payload slots
are ignored. Division by zero and a decimal result that still exceeds the
port representation after reduction also set `fatal`.

## Benefit example

Save this as `benefit.catala_en`. The assertion describes which inputs the
proofs consider. It also runs as a check when the scope is evaluated.

~~~text
```catala
declaration scope Benefit:
  input caregiver content boolean
  input disability content boolean
  output benefit content money

scope Benefit:
  assertion not (caregiver and disability)

  label baseline
  definition benefit equals $100

  exception baseline
  definition benefit under condition caregiver consequence equals $160

  exception baseline
  definition benefit under condition disability consequence equals $175
```
~~~

## Compilation

Run Catala first, then choose a simulator to build a runnable model. Both
simulators use `-DSIM` to enable the wrapper. Verilator's `--timing`
enables the wrapper's `#1` delay.

| Catala | Icarus Verilog | Verilator |
| --- | --- | --- |
| `catala --systemverilog --no-stdlib -s Benefit -o benefit.sv benefit.catala_en` | `iverilog -g2012 -DSIM -s _catala_Benefit_sim -o benefit.vvp benefit.sv` | `verilator --binary --timing -DSIM --top-module _catala_Benefit_sim --Mdir obj_dir -o benefit-sim benefit.sv` |
| Writes `benefit.sv` and `benefit.sby`. | Builds `benefit.vvp`. | Builds `obj_dir/benefit-sim`. |

Use `-s Scope` to select a scope, `-o FILE` to name the circuit output, and
`-W` to inline supported Catala module dependencies. Omitting `-s` emits all
local scopes in the same file. Omitting `-o` uses the source filename stem.
The `.sby` uses the circuit filename stem. With `-o -`, Catala streams the
SystemVerilog to stdout. Use a file destination to get the companion config.

| Output | Contents |
| --- | --- |
| `benefit.sv` | One combinational module named `catala_<Scope>` per selected scope, with `in_` and `out_` ports and a `fatal` output. The `FORMAL` block contains the proof checks. The `SIM` block contains a separate wrapper named `_catala_<Scope>_sim` that reads command-line inputs. |
| `benefit.sby` | A ready-to-run SymbiYosys configuration for the emitted modules. |

To use the circuit directly in hardware or a custom simulator driver, select
`catala_Benefit`. Drive its binary input ports, allow the combinational
signals to settle, and read the outputs when `fatal` is low.

## Verification

| Step | Catala source proof | Generated hardware proof |
| --- | --- | --- |
| Run | `catala proof --no-stdlib -s Benefit benefit.catala_en` | `sby -f benefit.sby` |
| Requires | The optional Catala proof plugin and Z3. | The generated `benefit.sv` and `benefit.sby`, SymbiYosys, and Bitwuzla. |
| Checks | Whether a required value can be missing or exceptions can overlap, under the scope assertions. | The same classes of obligations over the generated circuit's representable inputs, under the scope assertions and the generated input-domain assumptions. |
| Counterexamples | The source plugin reports values in Catala's formats. | SymbiYosys reports generated assertion labels and encoded inputs. The `FORMAL` block includes Catala line numbers next to its assertions. |

The benefit assertion excludes the case where both inputs are true from both
proofs. The generated hardware proof checks that the remaining cases have
unambiguous values. Icarus Verilog and Verilator can check the expected
amounts and `fatal` status on concrete cases.

The generated `.sby` reads the circuit in formal mode and selects the circuit
module as its proof top. One step covers the combinational circuit. When
several scopes are emitted, SymbiYosys runs one task per module, with its own
assumptions. Pass the module name after the `.sby` filename to select one
task. The configuration references the circuit at its compile-time path.
Regenerate the files if you move the circuit. If the configuration path
contains spaces, use `sby -t "path with spaces/benefit.sby"` to run in a
temporary work directory.

### Differences between the proofs

| Difference | Catala source proof | Generated hardware proof |
| --- | --- | --- |
| What the solver reasons about | Z3 works with a symbolic model of the source. It uses mathematical integers and can represent variable references as symbolic values and named calls as uninterpreted functions. | SymbiYosys reasons about the finite circuit. Definitions and statically resolved calls are evaluated by the generated logic. |
| Which definitions are checked | The plugin generates conditions for scope definitions. Select a scope with `-s`. | Each proof task checks the definitions of its selected scope. Check a callee's task separately to verify the callee's own definitions. |
| Which proof expressions can run | The plugin reports a translation failure when Z3 has no encoding for an expression, such as an `ErrorOnEmpty` term inside a condition. | The hardware proof requires conditions it can evaluate in the selected scope. A condition with a free function parameter outside a statically elaborated call cannot be evaluated there. |
| Evaluation errors | The source proof follows the solver's model of the expression. | If evaluating an assumption or obligation fails, for example during division by zero, a separate `defined_*` assertion identifies the failure. |

The two proofs can give different results when a condition depends on a
computed value. Both use scope assertions as assumptions. If those assumptions
contradict each other, the proof can have no admissible case to check. The
generated obligations cover missing values and overlapping exceptions.
Specific output values, failure behavior outside the assumptions, and a
general guarantee that `fatal` stays low require additional properties.

Use `assume` for the conditions that define the domain of an additional
property. Use `assert` for obligations such as an expected value or `!fatal`.
To compare two checks, use the same admissible cases and compare both the
status and the result. [Catala proof conditions](../compiler/verification/conditions.ml) ·
[SymbiYosys assumption and assertion semantics](https://yosyshq.readthedocs.io/projects/sby/en/stable/verilog.html)

### Numeric literal differences

The source proof plugin converts integer literals and money amounts in cents
to an OCaml `int` before passing them to Z3. Large literals can therefore
produce `Z.Overflow` before the solver checks the rules. For example, two
rules with different results and conditions
`score <= 1208925819614629174706176` and
`score >= 1208925819614629174706176` trigger that error in `catala proof`.
SymbiYosys reports an overlap at equality.

The source proof plugin also converts decimal literals through floating
point. For two rules with different results and conditions `ratio <= 0.1`
and `ratio >= 0.10000000000000000001`, the source proof reports an overlap
because the bounds round to the same value. The generated circuit keeps the
literals exact, and SymbiYosys reports a missing value for a ratio between
the two bounds.

<details>
<summary>Check all four inputs against an explicit reference</summary>

The reference below checks both the expected amount and the `fatal` response.
Save it as `benefit_reference.sv`. For a larger design, replace the reference
calculation with the rules or invariants you want to check.

```systemverilog
module benefit_check (
  input logic caregiver, disability,
  output logic fatal, ok
);
  logic signed [15:0] benefit, expected;
  logic outside_domain;

  catala_Benefit dut (
    .in_caregiver(caregiver), .in_disability(disability),
    .out_benefit(benefit), .fatal(fatal)
  );

  assign outside_domain = caregiver && disability;
  assign expected = caregiver ? 16'sd16000 :
                    disability ? 16'sd17500 : 16'sd10000;
  assign ok = (fatal == outside_domain) &&
              (outside_domain || benefit == expected);
endmodule

`ifdef FORMAL
module benefit_formal (input logic caregiver, disability);
  logic fatal, ok;
  benefit_check check (caregiver, disability, fatal, ok);
  always @* assert (ok);
endmodule
`else
module benefit_tb;
  logic caregiver, disability, fatal, ok;
  benefit_check check (caregiver, disability, fatal, ok);
  initial begin
    for (integer i = 0; i < 4; i = i + 1) begin
      {caregiver, disability} = i[1:0];
      #1;
      if (ok !== 1'b1)
        $fatal(1, "Caregiver=%b disability=%b fatal=%b",
               caregiver, disability, fatal);
    end
    $display("All four input combinations matched");
    $finish;
  end
endmodule
`endif
```

```sh
iverilog -g2012 -s benefit_tb -o benefit_reference.vvp benefit.sv benefit_reference.sv
vvp benefit_reference.vvp
```

The same testbench runs with Verilator. The `--timing` option supports the
testbench's `#1` delay.

```sh
verilator --binary --timing --top-module benefit_tb --Mdir obj_ref \
  benefit.sv benefit_reference.sv
./obj_ref/Vbenefit_tb
```

To check the same reference with SymbiYosys, save this separate
`benefit_reference.sby` in the same directory. Read the circuit without
`FORMAL` so this reference checks all four inputs, including the case the
generated proof excludes.

```ini
[options]
mode prove
depth 1

[engines]
smtbmc bitwuzla

[script]
read -sv benefit.sv
read -formal -sv benefit_reference.sv
prep -top benefit_formal

[files]
benefit.sv
benefit_reference.sv
```

```sh
sby -f benefit_reference.sby
```

</details>

## Interpretation and simulation

These commands evaluate the same case, with caregiver true and disability
false. For the two simulators, use the binaries from [Compilation](#compilation).

| Step | Catala | Icarus Verilog | Verilator |
| --- | --- | --- | --- |
| Run | `catala interpret --no-stdlib -s Benefit --output-format=json --input '{"caregiver":true,"disability":false}' benefit.catala_en` | `vvp benefit.vvp +in_caregiver=1 +in_disability=0` | `./obj_dir/benefit-sim +in_caregiver=1 +in_disability=0` |
| Input | Catala field names and JSON values. | One `+<input-port>=<value>` argument per input. | The same plusargs as Icarus Verilog. |
| Result | `{"benefit":"160.00"}`. | `fatal=0` and `out_benefit=16000`. | `fatal=0` and `out_benefit=16000`. |
| Failure | A reached false assertion is a Catala execution error. | A missing argument or an asserted `fatal` ends the run with an error. | The generated wrapper has the same behavior. |

In both simulators, the wrapper uses `$value$plusargs` to set the input ports,
waits for the circuit to settle, and prints the raw output port values. Run the
same executable again with different arguments to evaluate another case. For
another scope, use `_<generated module name>_sim` and the names in its module
declaration. Use `clerk test` to run checked-in Catala cases.
[Catala command reference](https://assets.catala-lang.org/catala.html)

Pass booleans as `0` or `1`, integers as signed decimal numbers, money as
signed decimal cents, and dates as decimal Unix timestamps. Pass other
inputs as packed hexadecimal digits without a `0x` prefix, using the
[port widths and encodings](#port-encoding).
Outputs use the same bases, with a `0x` prefix for hex.

| Caregiver | Disability | Catala benefit | Circuit benefit in cents | Circuit `fatal` |
| --- | --- | ---: | ---: | ---: |
| False | False | $100.00 | 10000 | 0 |
| True | False | $160.00 | 16000 | 0 |
| False | True | $175.00 | 17500 | 0 |
| True | True | Execution error | — | 1 |

<details>
<summary>Evaluate many inputs in one Verilator process</summary>

Build the model once and keep it in memory. The caller sets the input ports,
calls `eval()` to settle the combinational logic, and checks `fatal` before
reading the output. The initial native build takes time, and throughput
depends on the circuit and the workload.
[Verilator C++ model guide](https://verilator.org/guide/latest/connecting.html#connecting-to-c)

Save this as `benefit_eval.cpp`. It reads one pair of Boolean inputs per line
and prints cents or `fatal` for each case.

```cpp
#include "Vcatala_Benefit.h"
#include <iostream>

int main() {
    Vcatala_Benefit benefit;
    int caregiver, disability;
    while (std::cin >> caregiver >> disability) {
        if ((caregiver != 0 && caregiver != 1) ||
            (disability != 0 && disability != 1)) {
            std::cerr << "Expected two Boolean inputs (0 or 1)\n";
            return 2;
        }
        benefit.in_caregiver = caregiver;
        benefit.in_disability = disability;
        benefit.eval();
        if (benefit.fatal) {
            std::cout << "fatal\n";
        } else {
            // The generated benefit port holds signed 16-bit cents.
            const int bits = benefit.out_benefit;
            const int cents = bits >= 32768 ? bits - 65536 : bits;
            std::cout << cents << '\n';
        }
    }
    benefit.final();
}
```

Build the model and caller together with Verilator, a C++ compiler, and GNU
Make. This selects the emitted scope itself as the top module.

```sh
verilator --cc --exe --build --top-module catala_Benefit --Mdir obj_eval \
  benefit.sv benefit_eval.cpp
printf '0 0\n1 0\n0 1\n1 1\n' | ./obj_eval/Vcatala_Benefit
```

The four lines are `10000`, `16000`, `17500`, and `fatal`. The caller can
continue evaluating new inputs on the same model after a case sets `fatal`.

</details>

## Example coverage after structural equality

The run covered the compiler checkout's `tests`, `tests-extra`, and `doc`
collections and all tracked Catala sources in
[catala-examples at cf4c5ea](https://github.com/CatalaLang/catala-examples/tree/cf4c5ea).
A file can contain several scopes, and included scopes can appear under
multiple files. Counts below use `-W`.

| Check | Compiler examples | External examples |
| --- | ---: | ---: |
| Whole files that emitted | 195 / 353 | 29 / 92 |
| Whole files that did not emit | 158 | 63 |
| File–scope combinations that emitted | 265 / 388 | 124 / 265 |
| File–scope combinations that did not emit | 123 | 141 |
| Marked test scopes that emitted | 141 / 212 | 43 / 129 |
| Emitted marked test scopes that passed simulation | 140 / 141 | 43 / 43 |

The sweep includes intentional compiler-error inputs, include fragments, and
files with no scopes. The one emitted compiler test that failed simulation,
`tests/dec/good/infinite_precision.catala_en`, exceeds the decimal output
representation and also fails with the previous backend. In the external suite,
all 22 tests previously blocked at compound equality got past that comparison.
One then passed simulation, 19 reached a function-valued expression, and two
reached another unsupported expression.
