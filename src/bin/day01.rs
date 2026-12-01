use creusot_std::prelude::*;
use std::{collections::HashMap, hash::Hash};

#[logic]
#[requires(0 <= n)]
#[ensures(result <= n)]
#[variant(n)]
fn count<T>(s: Seq<T>, n: Int, t: T) -> Int {
    pearlite! {
        if n == 0 {
            0
        } else {
            count(s, n - 1, t) + if s[n-1] == t { 1 } else { 0 }
        }
    }
}

#[ensures(result@.len() <= 3)]
fn solve<T: Copy + Eq + Hash + DeepModel>(input: &[T]) -> Vec<T> {
    let mut h = HashMap::<T, usize>::new();
    #[invariant(forall<k: T::DeepModelTy> match h@.lookup(k) {
        None => count(input.deep_model(), produced.len(), k) == 0,
        Some(c) => count(input.deep_model(), produced.len(), k) == c@, 
    })]
    for t in input {
        match h.get(t) {
            None => { h.insert(*t, 1); }
            Some(&n) => { h.insert(*t, n + 1); }
        }
    }
    let mut top = Vec::new();
    #[invariant(top@.len() <= 3)]
    for (t, n) in h {
        #[invariant(true)]
        for (i, &(_, m)) in top.iter().enumerate() {
            if n > m {
                top.insert(i, (t, n));
                top.truncate(3);
                break;
            }
        }
    }
    top.into_iter().map(|(t, _)| t).collect()
}

#[trusted]
fn read() -> Vec<usize> {
    std::io::stdin().lines().map(|line| line.unwrap().parse().unwrap()).collect()
}

#[trusted]
fn main() {
    let input = read();
    let output = solve(&input);
    println!("{}", output[0] * output[1] * output[2]);
}
