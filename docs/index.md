# Regolith Docs

The storage engine for software that doesn't wait for a person. From the first key to production, one idea at a time.

Software used to be paced by people. Someone filled in a form, a server answered, a database committed one request at a time, and everything in between could afford to wait. Agents work differently. They plan, call tools, write intermediate state, branch, retry and roll back, and many of them run at once: on servers, in browsers and on devices at the edge. The data layer under them has to keep up, and most of the tools agents use today were designed for the human pace.

Regolith is an embedded, transactional key-value engine written in pure Rust. It lives inside your process, so there's no server to deploy or reach. Its commit path is lock-free, its reads load a published view without taking a lock, and its calls return `Pending` instead of putting a thread to sleep. Each page below takes one part and explains what it does, why it works that way and how you use it.

#### Built for people

- One request at a time, paced by a person
- A database server to deploy, secure and reach over the network
- Calls that block a thread while they wait for the disk or a lock
- Readers that queue behind writers
- Recovery that assumes an operator is watching

#### Built for agents

- Many concurrent writers through one lock-free commit pipeline
- Embedded in the process, the browser tab or the device
- Calls that complete or return `Pending`, never block
- Snapshot reads that never take a lock
- A write-ahead log that tells a crash from damage on its own

## Where to start

- **New to Regolith:** start with [Why Regolith](https://sourcenetwork.github.io/regolith/docs/why.html), then read [Setup](https://sourcenetwork.github.io/regolith/docs/setup.html) and [How it works](https://sourcenetwork.github.io/regolith/docs/how-it-works.html). Everything else builds on those three.
- **Building an agent runtime or a tool server:** [Transactions](https://sourcenetwork.github.io/regolith/docs/transactions.html), [Snapshots](https://sourcenetwork.github.io/regolith/docs/snapshots.html) and [Calls that never block](https://sourcenetwork.github.io/regolith/docs/non-blocking.html) cover concurrent state.
- **Shipping to a browser or a device:** [Platforms](https://sourcenetwork.github.io/regolith/docs/platforms.html), then [Durability and recovery](https://sourcenetwork.github.io/regolith/docs/durability.html).
- **Looking for one item:** press `Ctrl K` or `/` to search these pages, or open the [API reference](https://docs.rs/regolith) for any type or method.

The page: https://sourcenetwork.github.io/regolith/docs/
