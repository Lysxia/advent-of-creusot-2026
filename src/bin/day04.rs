use creusot_std::prelude::*;

#[trusted]
fn main() {
    let _is_phase_2 = std::env::args().any(|arg| arg == "2");
    let input = read();
    let output = solve(input);
    println!("{output}");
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

#[ensures(true)]
fn barcode<T: Wild>(input: &[T]) -> Vec<T> {
    #[invariant(true)]
    'outer: for i in 1..input.len() {
        if input.len() % i != 0 {
            continue;
        }
        let mut code = input[..i].to_vec();
        #[invariant(code@.len() == i@)]
        for j in i..input.len() {
            let x = input[j];
            let c = &mut code[j % i];
            if x.is_wildcard() || *c == x {
                continue;
            }
            if c.is_wildcard() {
                *c = x;
            } else {
                continue 'outer;
            }
        }
        for c in code.iter_mut() {
            if c.is_wildcard() {
                *c = Wild::one();
            }
        }
        return code;
    }
    Vec::new()
}

trait Wild: Copy + Eq + DeepModel {
    fn is_wildcard(self) -> bool;

    #[logic]
    fn is_wildcard_log(self) -> bool;

    fn one() -> Self;

    #[logic]
    fn one_log() -> Self;
}

impl Wild for u8 {
    #[logic_alias(Self::is_wildcard_log)]
    fn is_wildcard(self) -> bool {
        self == 63 // '?' as u8
    }

    #[logic(open)]
    fn is_wildcard_log(self) -> bool {
        pearlite! {
            self == 63u8
        }
    }

    #[logic_alias(Self::one_log)]
    fn one() -> Self {
        114 // 'r' as u8
    }

    #[logic]
    fn one_log() -> Self {
        114u8
    }
}
