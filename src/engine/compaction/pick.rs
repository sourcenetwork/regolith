//! Which table of a level below L0 a size-triggered pass takes.

use std::sync::Arc;

use super::super::manifest::overlapping;
use super::super::sstable::LiveSst;
use super::claims::is_held;

/// A table a pass could take.
pub(super) struct Choice<'v> {
    pub(super) table: &'v Arc<LiveSst>,
    /// The tables of the next level it overlaps.
    pub(super) overlap: &'v [Arc<LiveSst>],
    /// What they hold, in bytes.
    rewritten: u64,
}

impl Choice<'_> {
    /// Whether this one rewrites fewer bytes for each byte it moves.
    fn cheaper_than(&self, other: &Self) -> bool {
        u128::from(self.rewritten) * u128::from(other.table.meta.file_size)
            < u128::from(other.rewritten) * u128::from(self.table.meta.file_size)
    }
}

/// The table of `level` whose pass rewrites the fewest bytes of `below`, the
/// next level, for each byte it moves there; the first in key order when
/// several do. A table another pass holds, or whose overlap one does, is not
/// a choice. `None` when there is none left.
///
/// Any table would do for the bound on the level's size (`debt.rs`). This one
/// makes the level smaller at the least cost, and so soonest.
pub(super) fn cheapest<'v>(
    level: &'v [Arc<LiveSst>],
    below: &'v [Arc<LiveSst>],
) -> Option<Choice<'v>> {
    let mut best: Option<Choice<'v>> = None;
    for table in level {
        if is_held(table) {
            continue;
        }
        let overlap = overlapping(below, &table.meta.smallest_key, &table.meta.largest_key);
        if overlap.iter().any(is_held) {
            continue;
        }
        let choice = Choice {
            table,
            overlap,
            rewritten: overlap.iter().map(|file| file.meta.file_size).sum(),
        };
        if best.as_ref().is_none_or(|best| choice.cheaper_than(best)) {
            best = Some(choice);
        }
    }
    best
}

#[cfg(all(test, not(loom)))]
mod tests {
    use super::super::test_tables::table;
    use super::*;
    use crate::portability::Ordering;

    #[test]
    fn the_table_that_rewrites_the_least_per_byte_goes_first() {
        let dir = tempfile::TempDir::new().unwrap();
        let level = [
            table(&dir, 1, "a", "c", 100),
            // Twice the size of the first over the same overlap.
            table(&dir, 2, "d", "f", 200),
            table(&dir, 3, "g", "i", 200),
        ];
        let below = [
            table(&dir, 4, "a", "b", 300),
            table(&dir, 5, "d", "e", 300),
            table(&dir, 6, "g", "h", 200),
            table(&dir, 7, "i", "k", 101),
        ];
        let picked =
            |level, below| cheapest(level, below).map(|c| (c.table.meta.file_id, c.overlap.len()));
        assert_eq!(picked(&level, &below), Some((2, 1)));

        // Its overlap is held, then the table itself: the next best, 301
        // bytes for 200.
        below[1].claimed.store(true, Ordering::Release);
        assert_eq!(picked(&level, &below), Some((3, 2)));
        below[1].claimed.store(false, Ordering::Release);
        level[1].claimed.store(true, Ordering::Release);
        assert_eq!(picked(&level, &below), Some((3, 2)));

        for held in &level {
            held.claimed.store(true, Ordering::Release);
        }
        assert_eq!(picked(&level, &below), None);
    }

    #[test]
    fn a_table_over_nothing_beats_any_other_and_the_first_wins_a_tie() {
        let dir = tempfile::TempDir::new().unwrap();
        let level = [
            table(&dir, 1, "a", "b", 1_000_000),
            table(&dir, 2, "m", "n", 1),
            table(&dir, 3, "x", "y", 1),
        ];
        let below = [table(&dir, 4, "a", "b", 1)];
        let picked = cheapest(&level, &below).unwrap();
        assert_eq!((picked.table.meta.file_id, picked.overlap.len()), (2, 0));
    }
}
