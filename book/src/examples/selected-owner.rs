use std::cell::RefCell;

type CloseLog = RefCell<Vec<&'static str>>;

struct Handle<'a> {
    name: &'static str,
    handler: &'a CloseLog,
}

impl Drop for Handle<'_> {
    fn drop(&mut self) {
        self.handler.borrow_mut().push(self.name);
    }
}

struct Pair<'a> {
    left: Handle<'a>,
    right: Handle<'a>,
}

fn pair(handler: &CloseLog) -> Pair<'_> {
    Pair {
        left: Handle {
            name: "left",
            handler,
        },
        right: Handle {
            name: "right",
            handler,
        },
    }
}

fn pass_pair(p: Pair<'_>) -> Pair<'_> {
    p
}

#[test]
fn selecting_from_an_outer_place_leaves_the_sibling_there() {
    let closed = CloseLog::default();
    let p = pair(&closed);
    let left = {
        let Pair { left: h, .. } = p;
        h
    };

    assert!(closed.borrow().is_empty());
    let right = p.right;
    drop(right);
    assert_eq!(closed.borrow().as_slice(), ["right"]);
    drop(left);
    assert_eq!(closed.borrow().as_slice(), ["right", "left"]);
}

#[test]
fn selecting_from_a_call_leaves_the_sibling_in_the_inner_scope() {
    let closed = CloseLog::default();
    let p = pair(&closed);
    let left = {
        let owner = pass_pair(p);
        let Pair { left: h, .. } = owner;
        assert!(closed.borrow().is_empty());
        h
    };

    assert_eq!(closed.borrow().as_slice(), ["right"]);
    drop(left);
    assert_eq!(closed.borrow().as_slice(), ["right", "left"]);
}

#[test]
fn an_unnamed_selection_from_an_outer_place_moves_nothing() {
    let closed = CloseLog::default();
    let p = pair(&closed);
    {
        let Pair { left: _, .. } = p;
    }

    assert!(closed.borrow().is_empty());
    let whole = pass_pair(p);
    assert!(closed.borrow().is_empty());
    drop(whole);
    assert_eq!(closed.borrow().as_slice(), ["left", "right"]);
}

#[test]
fn an_unnamed_selection_from_a_call_leaves_both_fields_in_the_inner_scope() {
    let closed = CloseLog::default();
    let p = pair(&closed);
    {
        let owner = pass_pair(p);
        let Pair { left: _, .. } = owner;
        assert!(closed.borrow().is_empty());
    }

    assert_eq!(closed.borrow().as_slice(), ["left", "right"]);
}
