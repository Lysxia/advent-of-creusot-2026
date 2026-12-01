use creusot_std::prelude::*;
use std::{collections::HashMap, hash::Hash};

#[logic]
#[requires(0 <= n && n <= s.len())]
#[ensures(0 <= result && result <= n)]
#[ensures((result > 0) == s[..n].contains(t))]
#[variant(n)]
fn count_to<T>(s: Seq<T>, n: Int, t: T) -> Int {
    pearlite! {
        if n == 0 {
            0
        } else {
            count_to(s, n - 1, t) + if s[n-1] == t { 1 } else { 0 }
        }
    }
}

#[logic]
#[ensures(0 <= result && result <= s.len())]
#[ensures((result > 0) == s.contains(t))]
fn count<T>(s: Seq<T>, t: T) -> Int {
    count_to(s, s.len(), t)
}

#[ensures(result@.len() <= 3)]
#[ensures(forall<i, j> 0 <= i && i < j && j < result@.len() ==> count(input.deep_model(), result@[i].deep_model()) >= count(input.deep_model(), result@[j].deep_model()))]
#[ensures(result@.len() < 3 ==>
    forall<t> input.deep_model().contains(t) ==> exists<i: Int> result@[i].deep_model() == t)]
fn solve<T: Copy + Eq + Hash + DeepModel>(input: &[T]) -> Vec<T> {
    let _ = snapshot! { Seq::<(T, usize)>::concat_contains };

    let h = count_all(input);
    let mut top: Vec<(T, usize)> = Vec::new();
    #[invariant(top@.len() <= 3)]
    #[invariant(forall<i> 0 <= i && i < top@.len() ==> top@[i].1@ == count(input.deep_model(), top@[i].0.deep_model()))]
    #[invariant(forall<i, j> 0 <= i && i < j && j < top@.len() ==> top@[i].1@ >= top@[j].1@)]
    #[invariant(produced.len() < 3 ==> top@.len() == produced.len() &&
        forall<p> top@.contains(p) == produced.contains(p))]
    #[invariant(3 <= produced.len() ==> top@.len() == 3)]
    for (t, n) in h {
        let i = find_index(&top, |&(_, m)| n > m);
        if i < 3 {
            let old_top = snapshot!(top@);
            top.insert(i, (t, n));
            let _ = snapshot! { insert_contains(*old_top, top@, i@, (t, n)) };
            top.truncate(3);
        }
    }
    proof_assert! { top@.len() < 3 ==>
        forall<t> input.deep_model().contains(t) ==> exists<i: Int> top@[i].0.deep_model() == t };
    let _top = snapshot!(top);
    let r: Vec<T> = top.into_iter().map(|(t, _)| t).collect();
    proof_assert! { r@ == _top@.map(|q: (T, usize)| q.0) };
    r
}

#[ensures(forall<k: T::DeepModelTy> match result@.lookup(k) {
    None => count(input.deep_model(), k) == 0,
    Some(c) => c@ > 0 && count(input.deep_model(), k) == c@,
})]
#[ensures(forall<t> input.deep_model().contains(t) ==> result@.contains(&t))]
fn count_all<T: Copy + Eq + Hash + DeepModel>(input: &[T]) -> HashMap<T, usize> {
    let mut h = HashMap::<T, usize>::new();
    #[invariant(forall<k: T::DeepModelTy> match h@.lookup(k) {
        None => count_to(input.deep_model(), produced.len(), k) == 0,
        Some(c) => c@ > 0 && count_to(input.deep_model(), produced.len(), k) == c@,
    })]
    for t in input {
        match h.get(t) {
            None => {
                h.insert(*t, 1);
            }
            Some(&n) => {
                h.insert(*t, n + 1);
            }
        }
    }
    h
}

#[logic(opaque)]
#[requires(0 <= i && i <= s1.len() && s2.len() == s1.len() + 1)]
#[requires(forall<j> 0 <= j && j < i ==> s2[j] == s1[j])]
#[requires(s2[i] == x)]
#[requires(forall<j> i < j && j < s2.len() ==> s2[j] == s1[j - 1])]
#[ensures(forall<p> s2.contains(p) == (s1.contains(p) || p == x))]
fn insert_contains<T>(s1: Seq<T>, s2: Seq<T>, i: Int, x: T) {}

#[requires(forall<t> s@.contains(t) ==> p.precondition((&t,)))]
#[ensures(result@ <= s@.len())]
#[ensures(forall<i> 0 <= i && i < result@ ==> p.postcondition((&s@[i],), false))]
#[ensures(result@ < s@.len() ==> p.postcondition((&s@[result@],), true))]
fn find_index<T>(s: &[T], p: impl Fn(&T) -> bool) -> usize {
    #[invariant(forall<j> 0 <= j && j < produced.len() ==> p.postcondition((&s@[j],), false))]
    for (i, t) in s.iter().enumerate() {
        if p(t) {
            return i;
        }
    }
    s.len()
}

#[trusted]
fn read() -> Vec<usize> {
    std::io::stdin()
        .lines()
        .map(|line| line.unwrap().parse().unwrap())
        .collect()
}

#[trusted]
fn main() {
    let input = read();
    let output = solve(&input);
    println!("{}", output[0] * output[1] * output[2]);
}
