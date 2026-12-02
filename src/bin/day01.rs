use creusot_std::prelude::*;
use std::{collections::HashMap, hash::Hash};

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
#[ensures(forall<i, t> 0 <= i && i < result@.len()
    && count(input.deep_model(), t) > count(input.deep_model(), result@[i].deep_model())
    ==> exists<j> 0 <= j && j < i && result@[j].deep_model() == t)]
#[ensures(result@.len() < 3 ==>
    forall<t> input.deep_model().contains(t) ==> exists<i: Int> result@[i].deep_model() == t)]
fn solve<T: Copy + Eq + Hash + DeepModel>(input: &[T]) -> Vec<T> {
    let _ = snapshot! { Seq::<(T, usize)>::concat_contains };
    let _ = snapshot! { Seq::<(T, usize)>::concat_empty };

    let h = count_all(input);
    let _hm = snapshot!(h@);
    let mut top: Vec<(T, usize)> = Vec::new();
    #[invariant(top@.len() <= 3)]
    #[invariant(forall<i> 0 <= i && i < top@.len() ==> top@[i].1@ == count(input.deep_model(), top@[i].0.deep_model()))]
    #[invariant(forall<i, j> 0 <= i && i < j && j < top@.len() ==> top@[i].1@ >= top@[j].1@)]
    #[invariant(forall<p> produced.contains(p) ==> dominated(top@, p))]
    #[invariant(produced.len() < 3 ==> top@.len() == produced.len() &&
        forall<p> top@.contains(p) == produced.contains(p))]
    #[invariant(3 <= produced.len() ==> top@.len() == 3)]
    for (t, n) in h {
        let i = find_index(&top, |&(_, m)| n > m);
        if i < 3 {
            proof_assert! { _hm.lookup(t.deep_model()) == Some(n) };
            let _old_top = snapshot!(top@);
            top.insert(i, (t, n));
            let _ = snapshot! { insert_contains(*_old_top, top@, i@, (t, n)) };
            let _ = snapshot! { insert_dominated(*_old_top, top@, i@, (t, n)) };
            let _inserted = snapshot!(top@);
            top.truncate(3);
            let _ = snapshot! { if 3 < _inserted.len() { truncate_dominated(*_inserted, 3) } };
        }
    }
    top.into_iter().map(|(t, _)| t).collect()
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

/// `s2` is `s1` with `x` inserted at index `i`.
#[logic]
fn is_insert<T>(s1: Seq<T>, s2: Seq<T>, i: Int, x: T) -> bool {
    pearlite! {
        0 <= i && i <= s1.len() && s2.len() == s1.len() + 1
        && (forall<j> 0 <= j && j < i ==> s2[j] == s1[j])
        && s2[i] == x
        && (forall<j> i < j && j < s2.len() ==> s2[j] == s1[j - 1])
    }
}

#[logic(opaque)]
#[requires(is_insert(s1, s2, i, x))]
#[ensures(forall<p> s2.contains(p) == (s1.contains(p) || p == x))]
fn insert_contains<T>(s1: Seq<T>, s2: Seq<T>, i: Int, x: T) {}

/// Every element of `s` with a smaller count than `p` comes after `p` in `s`.
#[logic]
fn dominated<T>(s: Seq<(T, usize)>, p: (T, usize)) -> bool {
    pearlite! {
        forall<i> 0 <= i && i < s.len() && p.1@ > s[i].1@
            ==> exists<j> 0 <= j && j < i && s[j] == p
    }
}

#[logic(opaque)]
#[requires(is_insert(s1, s2, k, x))]
#[requires(forall<j> 0 <= j && j < k ==> x.1@ <= s1[j].1@)]
#[requires(k < s1.len() ==> x.1@ > s1[k].1@)]
#[ensures((forall<i, j> 0 <= i && i < j && j < s1.len() ==> s1[i].1@ >= s1[j].1@)
    ==> forall<i, j> 0 <= i && i < j && j < s2.len() ==> s2[i].1@ >= s2[j].1@)]
#[ensures(dominated(s2, x))]
#[ensures(forall<p> dominated(s1, p) && (k < s1.len() || s1.contains(p)) ==> dominated(s2, p))]
fn insert_dominated<T>(s1: Seq<(T, usize)>, s2: Seq<(T, usize)>, k: Int, x: (T, usize)) {}

#[logic(opaque)]
#[requires(0 <= n && n <= s.len())]
#[ensures(s[..n].len() == n)]
#[ensures(forall<i> 0 <= i && i < n ==> s[..n][i] == s[i])]
#[ensures(forall<p> dominated(s, p) ==> dominated(s[..n], p))]
fn truncate_dominated<T>(s: Seq<(T, usize)>, n: Int) {}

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
