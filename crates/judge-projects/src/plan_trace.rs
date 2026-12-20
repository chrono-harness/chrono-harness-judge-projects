//! Emit tracing-tunnel records with each worker's parent resolved before transport.
#[cfg(not(verus_keep_ghost))]
use vstd::prelude::verus;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

verus! {
/// After the first failed frame, keep its error and skip every later write.
pub fn publish_frame<E, F: FnOnce() -> Option<E>>(first_error: &mut Option<E>, write: F)
    requires old(first_error).is_none() ==> write.requires(()),
    ensures
        old(first_error).is_some() ==> *final(first_error) == *old(first_error),
        old(first_error).is_none() ==> write.ensures((), *final(first_error)),
{
    if first_error.is_none() {
        *first_error = write();
    }
}
}

#[cfg(not(verus_keep_ghost))]
use tracing::{
    Event, Metadata, Subscriber,
    span::{Attributes, Id, Record},
    subscriber::Interest,
};
#[cfg(not(verus_keep_ghost))]
use tracing_subscriber::{Layer, layer::Context, registry::LookupSpan};
#[cfg(not(verus_keep_ghost))]
use tracing_tunnel::{TracedValues, TracingEvent};

#[cfg(not(verus_keep_ghost))]
pub struct PlanTrace<F>(pub F);

#[cfg(not(verus_keep_ghost))]
// verus-boundary 24bf0866acbff8bd0445ff9296e317a8d6c6ccc47b918b67c54cd04587dcd93c Frame one tracing_tunnel event as JSON on locked stderr and flush.
pub(crate) fn write_frame(event: &TracingEvent) -> std::io::Result<()> {
    use std::io::Write;
    let mut dest = std::io::stderr().lock();
    dest.write_all(b"chrono-trace-v1 ")?;
    serde_json::to_writer(&mut dest, event)?;
    dest.write_all(b"\n")?;
    dest.flush()
}

#[cfg(not(verus_keep_ghost))]
// verus-boundary 232127168874d9032764a781e5e6bebd51bf0a96d291e855eecdc1689a0a617c Expose the tracing callsite address as a process-local identifier.
fn metadata_id(metadata: &'static Metadata<'static>) -> u64 {
    metadata as *const _ as usize as u64
}

#[cfg(not(verus_keep_ghost))]
impl<S, F> Layer<S> for PlanTrace<F>
where
    S: Subscriber + for<'a> LookupSpan<'a>,
    F: Fn(TracingEvent) + Send + Sync + 'static,
{
    // verus-boundary 371fe49b5c37b9fad260f13300b9c7562fe79b95a54d35fd98940838d584bde1 Forward tracing metadata to the trace subscriber at registration.
    fn register_callsite(&self, metadata: &'static Metadata<'static>) -> Interest {
        (self.0)(TracingEvent::NewCallSite {
            id: metadata_id(metadata),
            data: metadata.into(),
        });
        Interest::always()
    }

    // verus-boundary 52fa42a11580e450e17c2500b4d9074ae10b3414558683ad3a6ae21a2d0972c9 Encode the tracing registry's parent, metadata and span values.
    fn on_new_span(&self, attrs: &Attributes<'_>, id: &Id, ctx: Context<'_, S>) {
        let span = ctx
            .span(id)
            .expect("span registered before layer notification");
        (self.0)(TracingEvent::NewSpan {
            id: id.into_u64(),
            parent_id: span.parent().map(|parent| parent.id().into_u64()),
            metadata_id: metadata_id(attrs.metadata()),
            values: TracedValues::from_values(attrs.values()),
        });
    }

    // verus-boundary 47e754407041e9d2370d96b8b7857a9d220f1be7b4625864aef0224238f8ade0 Transmit recorded tracing fields with the originating span ID.
    fn on_record(&self, id: &Id, values: &Record<'_>, _: Context<'_, S>) {
        (self.0)(TracingEvent::ValuesRecorded {
            id: id.into_u64(),
            values: TracedValues::from_record(values),
        });
    }

    // verus-boundary 3593c49d60152d0eff842370ee1b4f8099f28ea9025baf3431db8a995f5d8fe5 Forward the two supplied tracing span IDs in their original direction.
    fn on_follows_from(&self, id: &Id, follows: &Id, _: Context<'_, S>) {
        (self.0)(TracingEvent::FollowsFrom {
            id: id.into_u64(),
            follows_from: follows.into_u64(),
        });
    }

    // verus-boundary 22c1f597338f733082bc685b20be79ea4cd027aad9e3f6edb882b3765a654ca0 Read the current tracing parent and send the corresponding event values.
    fn on_event(&self, event: &Event<'_>, ctx: Context<'_, S>) {
        (self.0)(TracingEvent::NewEvent {
            metadata_id: metadata_id(event.metadata()),
            parent: ctx.event_span(event).map(|span| span.id().into_u64()),
            values: TracedValues::from_event(event),
        });
    }

    // verus-boundary 99856e63633a06bf885d7a83ac1bccd56596a85875354ac612f17a97eb391660 Report the tracing subscriber's dropped span ID.
    fn on_close(&self, id: Id, _: Context<'_, S>) {
        (self.0)(TracingEvent::SpanDropped { id: id.into_u64() });
    }
}
