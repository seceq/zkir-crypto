//! AIR Constraint Satisfaction Tests
//!
//! These tests verify that the generated traces actually satisfy
//! the AIR constraints by running eval_constraints through a test AirBuilder.

use p3_air::AirBuilder;
use p3_field::{PrimeCharacteristicRing, PrimeField32};
use p3_mersenne_31::Mersenne31;
use p3_matrix::dense::RowMajorMatrix;

use zkir_crypto::generated::gadgets::*;

type F = Mersenne31;

// ============================================================================
// Test AirBuilder that panics on constraint violations
// ============================================================================

/// A simple AirBuilder for testing that panics if any constraint fails
struct TestConstraintBuilder<'a> {
    trace: &'a [F],
    constraint_count: usize,
    failed_constraints: Vec<(usize, String)>,
}

impl<'a> TestConstraintBuilder<'a> {
    fn new(trace: &'a [F]) -> Self {
        Self {
            trace,
            constraint_count: 0,
            failed_constraints: Vec::new(),
        }
    }

    fn check_results(&self) -> Result<usize, String> {
        if self.failed_constraints.is_empty() {
            Ok(self.constraint_count)
        } else {
            let msgs: Vec<String> = self.failed_constraints
                .iter()
                .map(|(i, msg)| format!("Constraint {}: {}", i, msg))
                .collect();
            Err(format!("{} constraints failed:\n{}",
                self.failed_constraints.len(),
                msgs.join("\n")))
        }
    }
}

impl<'a> AirBuilder for TestConstraintBuilder<'a> {
    type F = F;
    type Expr = F;
    type Var = F;
    type M = RowMajorMatrix<F>;

    fn main(&self) -> Self::M {
        RowMajorMatrix::new(self.trace.to_vec(), self.trace.len())
    }

    fn is_first_row(&self) -> Self::Expr {
        F::ONE
    }

    fn is_last_row(&self) -> Self::Expr {
        F::ONE
    }

    fn is_transition_window(&self, _size: usize) -> Self::Expr {
        F::ZERO // Single row, no transitions
    }

    fn assert_zero<I: Into<Self::Expr>>(&mut self, x: I) {
        let val = x.into();
        self.constraint_count += 1;
        if val != F::ZERO {
            self.failed_constraints.push((
                self.constraint_count,
                format!("Expected 0, got {}", val.as_canonical_u32())
            ));
        }
    }

    fn assert_one<I: Into<Self::Expr>>(&mut self, x: I) {
        let val = x.into();
        self.constraint_count += 1;
        if val != F::ONE {
            self.failed_constraints.push((
                self.constraint_count,
                format!("Expected 1, got {}", val.as_canonical_u32())
            ));
        }
    }

    fn assert_eq<I1: Into<Self::Expr>, I2: Into<Self::Expr>>(&mut self, x: I1, y: I2) {
        let x_val = x.into();
        let y_val = y.into();
        self.constraint_count += 1;
        if x_val != y_val {
            self.failed_constraints.push((
                self.constraint_count,
                format!("Expected {} == {}", x_val.as_canonical_u32(), y_val.as_canonical_u32())
            ));
        }
    }
}

// ============================================================================
// Helper to test a gadget's constraints
// ============================================================================

fn test_gadget_constraints<G>(inputs: &[u64], trace_width: usize)
where
    G: GadgetConstraints,
{
    let trace = G::generate_trace(inputs);
    assert_eq!(trace.len(), trace_width, "Trace width mismatch");

    let mut builder = TestConstraintBuilder::new(&trace);
    G::eval_constraints(&mut builder, &trace);

    match builder.check_results() {
        Ok(count) => println!("  {} constraints satisfied", count),
        Err(msg) => panic!("Constraint check failed:\n{}", msg),
    }
}

/// Trait to unify gadget testing interface
trait GadgetConstraints {
    fn generate_trace(inputs: &[u64]) -> Vec<F>;
    fn eval_constraints<AB: AirBuilder<F = F>>(builder: &mut AB, trace: &[AB::Var]);
}

// Implement for each gadget
impl GadgetConstraints for XorGadget {
    fn generate_trace(inputs: &[u64]) -> Vec<F> {
        XorGadget::generate_trace(inputs)
    }
    fn eval_constraints<AB: AirBuilder<F = F>>(builder: &mut AB, trace: &[AB::Var]) {
        XorGadget::eval_constraints(builder, trace)
    }
}

impl GadgetConstraints for AndGadget {
    fn generate_trace(inputs: &[u64]) -> Vec<F> {
        AndGadget::generate_trace(inputs)
    }
    fn eval_constraints<AB: AirBuilder<F = F>>(builder: &mut AB, trace: &[AB::Var]) {
        AndGadget::eval_constraints(builder, trace)
    }
}

impl GadgetConstraints for OrGadget {
    fn generate_trace(inputs: &[u64]) -> Vec<F> {
        OrGadget::generate_trace(inputs)
    }
    fn eval_constraints<AB: AirBuilder<F = F>>(builder: &mut AB, trace: &[AB::Var]) {
        OrGadget::eval_constraints(builder, trace)
    }
}

impl GadgetConstraints for NotGadget {
    fn generate_trace(inputs: &[u64]) -> Vec<F> {
        NotGadget::generate_trace(inputs)
    }
    fn eval_constraints<AB: AirBuilder<F = F>>(builder: &mut AB, trace: &[AB::Var]) {
        NotGadget::eval_constraints(builder, trace)
    }
}

impl GadgetConstraints for Xor3Gadget {
    fn generate_trace(inputs: &[u64]) -> Vec<F> {
        Xor3Gadget::generate_trace(inputs)
    }
    fn eval_constraints<AB: AirBuilder<F = F>>(builder: &mut AB, trace: &[AB::Var]) {
        Xor3Gadget::eval_constraints(builder, trace)
    }
}

impl GadgetConstraints for Add32Gadget {
    fn generate_trace(inputs: &[u64]) -> Vec<F> {
        Add32Gadget::generate_trace(inputs)
    }
    fn eval_constraints<AB: AirBuilder<F = F>>(builder: &mut AB, trace: &[AB::Var]) {
        Add32Gadget::eval_constraints(builder, trace)
    }
}

// ============================================================================
// Tests
// ============================================================================

#[test]
fn test_xor_air_constraints() {
    println!("Testing XOR gadget AIR constraints:");

    // Test various inputs
    test_gadget_constraints::<XorGadget>(&[0x12345678, 0x9ABCDEF0], XorGadget::TRACE_WIDTH);
    test_gadget_constraints::<XorGadget>(&[0, 0], XorGadget::TRACE_WIDTH);
    test_gadget_constraints::<XorGadget>(&[0xFFFFFFFF, 0xFFFFFFFF], XorGadget::TRACE_WIDTH);
    test_gadget_constraints::<XorGadget>(&[0x55555555, 0xAAAAAAAA], XorGadget::TRACE_WIDTH);
}

#[test]
fn test_and_air_constraints() {
    println!("Testing AND gadget AIR constraints:");

    test_gadget_constraints::<AndGadget>(&[0x12345678, 0x9ABCDEF0], AndGadget::TRACE_WIDTH);
    test_gadget_constraints::<AndGadget>(&[0xFF00FF00, 0x0F0F0F0F], AndGadget::TRACE_WIDTH);
    test_gadget_constraints::<AndGadget>(&[0xFFFFFFFF, 0], AndGadget::TRACE_WIDTH);
}

#[test]
fn test_or_air_constraints() {
    println!("Testing OR gadget AIR constraints:");

    test_gadget_constraints::<OrGadget>(&[0x12345678, 0x9ABCDEF0], OrGadget::TRACE_WIDTH);
    test_gadget_constraints::<OrGadget>(&[0xF0F0F0F0, 0x0F0F0F0F], OrGadget::TRACE_WIDTH);
}

#[test]
fn test_not_air_constraints() {
    println!("Testing NOT gadget AIR constraints:");

    test_gadget_constraints::<NotGadget>(&[0x12345678], NotGadget::TRACE_WIDTH);
    test_gadget_constraints::<NotGadget>(&[0], NotGadget::TRACE_WIDTH);
    test_gadget_constraints::<NotGadget>(&[0xFFFFFFFF], NotGadget::TRACE_WIDTH);
}

#[test]
fn test_xor3_air_constraints() {
    println!("Testing XOR3 gadget AIR constraints:");

    test_gadget_constraints::<Xor3Gadget>(&[0x12345678, 0x9ABCDEF0, 0x55AA55AA], Xor3Gadget::TRACE_WIDTH);
    test_gadget_constraints::<Xor3Gadget>(&[0, 0, 0], Xor3Gadget::TRACE_WIDTH);
}

#[test]
fn test_add32_air_constraints() {
    println!("Testing ADD32 gadget AIR constraints:");

    test_gadget_constraints::<Add32Gadget>(&[0x12345678, 0x11111111], Add32Gadget::TRACE_WIDTH);
    test_gadget_constraints::<Add32Gadget>(&[0xFFFFFFFF, 1], Add32Gadget::TRACE_WIDTH); // overflow
    test_gadget_constraints::<Add32Gadget>(&[0, 0], Add32Gadget::TRACE_WIDTH);
}
