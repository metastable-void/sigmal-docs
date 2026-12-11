use std::cell::RefCell;
use std::io::{self, ErrorKind, Read};
use std::os::unix::net::UnixStream;
use std::rc::{Rc, Weak};

struct Parent {
    child: Rc<Child>,
    writer: Option<UnixStream>,
}

struct Child {
    parent: RefCell<ParentLink>,
}

enum ParentLink {
    Strong(Rc<Parent>),
    Weak(Weak<Parent>),
}

impl Child {
    fn parent(&self) -> Option<Rc<Parent>> {
        match &*self.parent.borrow() {
            ParentLink::Strong(p) => Some(Rc::clone(p)),
            ParentLink::Weak(p) => p.upgrade(),
        }
    }

    fn clear_parent(&self) {
        *self.parent.borrow_mut() = ParentLink::Weak(Weak::new());
    }
}

fn nodes(writer: Option<UnixStream>) -> (Rc<Parent>, Rc<Child>) {
    let child = Rc::new(Child {
        parent: RefCell::new(ParentLink::Weak(Weak::new())),
    });
    let parent = Rc::new(Parent {
        child: Rc::clone(&child),
        writer,
    });
    (parent, child)
}

fn sockets() -> io::Result<(UnixStream, UnixStream)> {
    let (peer, writer) = UnixStream::pair()?;
    peer.set_nonblocking(true)?;
    Ok((peer, writer))
}

fn expect_open(peer: &mut UnixStream) {
    assert_eq!(
        peer.read(&mut [0]).unwrap_err().kind(),
        ErrorKind::WouldBlock
    );
}

fn finish(parent: Rc<Parent>) -> Result<(), Rc<Parent>> {
    parent.child.clear_parent();
    let payload = Rc::try_unwrap(parent)?;
    drop(payload.writer);
    Ok(())
}

#[test]
fn another_owner_can_outlive_the_unlink() -> io::Result<()> {
    let (mut peer, writer) = sockets()?;
    let (parent, child) = nodes(Some(writer));
    *child.parent.borrow_mut() = ParentLink::Strong(Rc::clone(&parent));
    let extra = Rc::clone(&parent);
    let parent = finish(parent).err().expect("another owner still exists");
    assert!(child.parent().is_none());
    expect_open(&mut peer);
    drop(extra);
    assert!(finish(parent).is_ok());
    assert_eq!(peer.read(&mut [0])?, 0);
    Ok(())
}

#[test]
fn last_outside_owner_can_leave_the_writer_open() -> io::Result<()> {
    let (mut peer, writer) = sockets()?;
    let (parent, child) = nodes(Some(writer));
    *child.parent.borrow_mut() = ParentLink::Strong(Rc::clone(&parent));
    let observe_parent = Rc::downgrade(&parent);
    let observe_child = Rc::downgrade(&child);
    drop(parent);
    drop(child);
    assert_eq!(
        (observe_parent.strong_count(), observe_child.strong_count()),
        (1, 1)
    );
    expect_open(&mut peer);

    let child = observe_child.upgrade().unwrap();
    assert!(Rc::ptr_eq(&child.parent().unwrap().child, &child));
    child.clear_parent();
    assert!(observe_parent.upgrade().is_none());
    assert_eq!(peer.read(&mut [0])?, 0);
    drop(child);
    assert!(observe_child.upgrade().is_none());
    Ok(())
}

#[test]
fn a_successful_weak_upgrade_is_an_owner() -> io::Result<()> {
    let (mut peer, writer) = sockets()?;
    let (parent, child) = nodes(Some(writer));
    *child.parent.borrow_mut() = ParentLink::Weak(Rc::downgrade(&parent));
    let guard = child.parent().unwrap();
    drop(parent);
    expect_open(&mut peer);
    drop(guard);
    assert!(child.parent().is_none());
    assert_eq!(peer.read(&mut [0])?, 0);
    Ok(())
}

#[test]
fn a_separate_owner_can_close_while_the_cycle_is_live() -> io::Result<()> {
    let (mut peer, writer) = sockets()?;
    let (parent, child) = nodes(None);
    *child.parent.borrow_mut() = ParentLink::Strong(Rc::clone(&parent));
    let observe_child = Rc::downgrade(&child);
    drop(parent);
    drop(child);
    expect_open(&mut peer);
    drop(writer);
    assert_eq!(peer.read(&mut [0])?, 0);
    let child = observe_child.upgrade().unwrap();
    assert!(child.parent().is_some());
    child.clear_parent();
    Ok(())
}
