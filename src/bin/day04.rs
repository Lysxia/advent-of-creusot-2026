use creusot_std::prelude::*;

#[trusted]
fn main() {
    let is_phase_2 = std::env::args().any(|arg| arg == "2");
    if !is_phase_2 {
        let input = read();
        let output = solve(input);
        println!("{output}");
    } else {
        let input: Vec<u8> = read().into_iter().flatten().collect();
        let output = barcode(&input).len();
        println!("{output}")
    }
}

#[trusted]
fn read() -> Vec<Vec<u8>> {
    std::io::stdin()
        .lines()
        .map(|line| line.unwrap().as_bytes().to_vec())
        .collect()
}

#[trusted]
fn solve<T: Wild>(input: Vec<Vec<T>>) -> usize {
    input.iter().map(|v| barcode(&v).len()).sum()
}

#[ensures(refines(result@, input@))]
#[ensures(!exists<s: Seq<T>> s.len() < result@.len() && refines(s, input@))]
fn barcode<T: Wild>(input: &[T]) -> Vec<T> {
    #[invariant(forall<i> 1 <= i && i < iter.start@
        ==> !exists<s: Seq<T>> s.len() == i && refines(s, input@))]
    'outer: for i in 1..input.len() {
        let mut code = input[..i].to_vec();
        snapshot! { refines_init(input@, i@) };
        snapshot! { refines_init_2(input@, i@) };
        #[invariant(code@.len() == i@)]
        #[invariant(refines_up_to(input@, code@, iter.start@))]
        #[invariant(forall<s: Seq<T>> s.len() == i@ && refines(s, input@)
            ==> refines(s, code@))]
        for j in i..input.len() {
            let x = input[j];
            let _code = snapshot! { code@ };
            let c = &mut code[j % i];
            if x.is_wildcard() || *c == x {
                proof_assert! { code@ == *_code };
                snapshot! { refines_up_to_step(input@, code@, j@) };
                continue;
            }
            if c.is_wildcard() {
                *c = x;
                snapshot! { refines_up_to_update(input@, *_code, code@, j@) };
            } else {
                proof_assert! { forall<s: Seq<T>> s.len() == i@ && refines(s, input@)
                ==> input@[j@].is_wildcard() || s[j@ % i@] == input@[j@] };
                proof_assert! { !exists<s: Seq<T>> s.len() == i@ && refines(s, input@) };
                continue 'outer;
            }
        }
        proof_assert! { refines(code@, input@) };
        proof_assert! { forall<j> 1 <= j && j < i@ ==> !exists<s: Seq<T>> s.len() == j && refines(s, input@) }
        // for c in code.iter_mut() {
        //     if c.is_wildcard() {
        //         *c = Wild::RED;
        //     }
        // }
        return code;
    }
    proof_assert! { refines(input@, input@) };
    input.to_vec()
}

trait Wild: Copy + Eq + DeepModel {
    #[logic_alias(self.is_wildcard_log())]
    fn is_wildcard(self) -> bool;

    #[logic]
    fn is_wildcard_log(self) -> bool;

    // An arbitrary color
    const RED: Self;

    #[logic(law)]
    #[ensures(x.deep_model() == y.deep_model() ==> x == y)]
    fn inj_deep_model(x: Self, y: Self);

    #[logic(law)]
    #[ensures(forall<r> Clone::clone.postcondition((x,), r) ==> *x == r)]
    fn clone_copies(x: &Self);
}

impl Wild for u8 {
    #[logic_alias(self.is_wildcard_log())]
    fn is_wildcard(self) -> bool {
        self == 63 // '?' as u8
    }

    #[logic(open)]
    fn is_wildcard_log(self) -> bool {
        pearlite! {
            self == 63u8
        }
    }

    #[allow(dead_code)]
    const RED: Self = 114; // 'r' as u8;

    #[logic(law)]
    fn inj_deep_model(_: Self, _: Self) {}

    #[logic(law)]
    fn clone_copies(_: &Self) {}
}

#[logic]
fn refines<T: Wild>(x: Seq<T>, y: Seq<T>) -> bool {
    pearlite! {
        (y.len() == 0 || x.len() > 0) && forall<i> 0 <= i && i < y.len() ==> refines_one(x[i % x.len()], y[i])
    }
}

#[logic(inline)]
fn refines_one<T: Wild>(x: T, y: T) -> bool {
    y.is_wildcard_log() || x == y
}

#[logic]
#[ensures(code.len() > 0 && j == input.len() && result ==> refines(code, input))]
fn refines_up_to<T: Wild>(input: Seq<T>, code: Seq<T>, j: Int) -> bool {
    pearlite! {
        refines(code, input[..j])
    }
}

#[logic(opaque)]
#[requires(0 <= j && j < input.len())]
#[requires(code.len() > 0)]
#[requires(refines_up_to(input, code, j))]
#[requires(input[j].is_wildcard_log() || code[j % code.len()] == input[j])]
#[ensures(refines_up_to(input, code, j + 1))]
fn refines_up_to_step<T: Wild>(input: Seq<T>, code: Seq<T>, j: Int) {}

#[logic(opaque)]
#[requires(0 <= j && j < input.len())]
#[requires(code.len() > 0)]
#[requires(refines_up_to(input, code, j))]
#[requires(!input[j].is_wildcard_log())]
#[requires(code[j % code.len()].is_wildcard_log())]
#[requires(new_code == code.set(j % code.len(), input[j]))]
#[ensures(refines_up_to(input, new_code, j + 1))]
fn refines_up_to_update<T: Wild>(input: Seq<T>, code: Seq<T>, new_code: Seq<T>, j: Int) {}

#[logic(opaque)]
#[requires(0 < i && i <= input.len())]
#[ensures(refines_up_to(input, input[..i], i))]
fn refines_init<T: Wild>(input: Seq<T>, i: Int) {}

#[logic(opaque)]
#[requires(0 < i && i <= input.len())]
#[ensures(forall<s: Seq<T>> s.len() == i && refines(s, input) ==> refines(s, input[..i]))]
fn refines_init_2<T: Wild>(input: Seq<T>, i: Int) {}
