#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Unit {
    Left,
    Right,
    Seven,
    Nine,
}

use Unit::{Left, Nine, Right, Seven};

#[derive(Debug, PartialEq, Eq)]
enum Observation {
    Waiting,
    Value(u8),
    Cycle(Vec<Unit>),
}

// Each forwarding unit has one resolver lookup. None means the provider
// has yet to answer that lookup in this request.
type Links = [Option<Unit>; 2];

fn observe(links: &Links, mut unit: Unit) -> Observation {
    let mut path = Vec::new();
    loop {
        let slot = match unit {
            Left => 0,
            Right => 1,
            Seven => return Observation::Value(7),
            Nine => return Observation::Value(9),
        };
        if let Some(start) = path.iter().position(|&item| item == unit) {
            let mut cycle = path[start..].to_vec();
            cycle.push(unit);
            return Observation::Cycle(cycle);
        }
        path.push(unit);
        match links[slot] {
            Some(dependency) => unit = dependency,
            None => return Observation::Waiting,
        }
    }
}

fn check_cycle(chain: &[Unit], links: &Links) {
    assert!(chain.len() >= 2);
    assert_eq!(chain.first(), chain.last());
    for edge in chain.windows(2) {
        let slot = match edge[0] {
            Left => 0,
            Right => 1,
            _ => panic!("a number has no dependency"),
        };
        assert_eq!(links[slot], Some(edge[1]));
    }
}

fn check(mapping: [Unit; 2], order: [usize; 2], expected: Option<(u8, u8)>) {
    let mut links = [None, None];
    let mut earlier = [Observation::Waiting, Observation::Waiting];
    for slot in order {
        links[slot] = Some(mapping[slot]);
        for (previous, unit) in earlier.iter_mut().zip([Left, Right]) {
            let current = observe(&links, unit);
            if let Observation::Cycle(chain) = &current {
                check_cycle(chain, &links);
            }
            if *previous != Observation::Waiting {
                assert_eq!(*previous, current);
            }
            *previous = current;
        }
    }
    let result = match earlier {
        [Observation::Value(a), Observation::Value(b)] => Some((a, b)),
        [Observation::Cycle(_), _] | [_, Observation::Cycle(_)] => None,
        _ => panic!("both lookups have returned"),
    };
    assert_eq!(result, expected);
}

fn check_interleaved_roots(first_right: Unit, second_left: Unit, expected: [Option<u8>; 2]) {
    // Request 0 learns Left's edge first. Request 1 learns Right's.
    let answers = [
        [(0, Right), (1, first_right)],
        [(1, Left), (0, second_left)],
    ];
    for schedule in [
        [0, 1, 0, 1],
        [0, 0, 1, 1],
        [0, 1, 1, 0],
        [1, 0, 0, 1],
        [1, 0, 1, 0],
        [1, 1, 0, 0],
    ] {
        let mut links = [[None; 2]; 2];
        let mut received = [0; 2];
        for request in schedule {
            let (slot, target) = answers[request][received[request]];
            links[request][slot] = Some(target);
            received[request] += 1;

            if received == [1, 1] {
                assert_eq!(observe(&links[0], Left), Observation::Waiting);
                assert_eq!(observe(&links[1], Right), Observation::Waiting);
            }
        }

        for (request, entry) in [Left, Right].into_iter().enumerate() {
            let root = &links[request];
            let value = match observe(root, entry) {
                Observation::Value(n) => Some(n),
                Observation::Cycle(chain) => {
                    check_cycle(&chain, root);
                    None
                }
                Observation::Waiting => panic!("both lookups have returned"),
            };
            assert_eq!(value, expected[request]);
            assert_eq!(observe(root, Seven), Observation::Value(7));
        }
    }
}

fn main() {
    let units = [Left, Right, Seven, Nine];
    // Rows give Left's target and columns give Right's, in the order above.
    let expected = [
        [None, None, None, None],
        [None, None, Some((7, 7)), Some((9, 9))],
        [Some((7, 7)), None, Some((7, 7)), Some((7, 9))],
        [Some((9, 9)), None, Some((9, 7)), Some((9, 9))],
    ];
    for (i, left) in units.iter().enumerate() {
        for (j, right) in units.iter().enumerate() {
            for order in [[0, 1], [1, 0]] {
                check([*left, *right], order, expected[i][j]);
            }
        }
    }

    // Both lookups can be pending without a cycle. The second response
    // distinguishes a back edge from a chain ending at a number.
    assert_eq!(observe(&[Some(Right), None], Left), Observation::Waiting);
    assert_eq!(
        observe(&[Some(Right), Some(Left)], Left),
        Observation::Cycle(vec![Left, Right, Left])
    );
    assert_eq!(
        observe(&[Some(Right), Some(Seven)], Left),
        Observation::Value(7)
    );

    check_interleaved_roots(Seven, Nine, [Some(7), Some(9)]);
    check_interleaved_roots(Seven, Right, [Some(7), None]);
    check_interleaved_roots(Left, Nine, [None, Some(9)]);
    check_interleaved_roots(Left, Right, [None, None]);
}
