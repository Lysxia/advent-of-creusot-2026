use creusot_std::prelude::{*, Clone};

#[trusted]
fn main() {
    let _is_phase_2 = std::env::args().any(|arg| arg == "2");
    let input = read();
    let output = solve(input);
    println!("{output}");
}

#[trusted]
fn read() -> Vec<Vec<Option<u8>>> {
    std::io::stdin()
        .lines()
        .map(|line| read_line(line.unwrap()))
        .collect()
}

#[trusted]
fn read_line(line: String) -> Vec<Option<u8>> {
    line.chars().map(|c| if c == '?' { None } else { Some(c as u8) }).collect()
}

#[trusted]
fn solve<T: Copy + Eq + Default>(input: Vec<Vec<Option<T>>>) -> usize {
    input.len()
}

#[ensures(true)]
fn barcode<T: Copy + Eq + Default>(input: Vec<Option<T>>) -> Vec<T> {
    for i in 1..input.len() {
        if input.len() % i != 0 {
            continue;
        }

    }
    Vec::new()
}
