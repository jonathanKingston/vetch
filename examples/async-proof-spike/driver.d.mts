/** Host calls for modules emitted by tools/compile_async.py. All numbers
 * transporting Rust values must be integers in [0, 2^32). */
export interface Waker {
  /** Synchronous notification. Queue any later poll and return immediately.
   * Bare void in TypeScript would silently allow an async callback. */
  wakeByRef(): void | undefined;
}
export interface Lifecycle {
  readonly frameDrops: number;
  readonly suspensionStarts: number;
  readonly suspensionDrops: number;
}
export interface SequenceLifecycle extends Lifecycle {
  readonly receiverDrops: number;
}
export type Phase = 0 | 1 | 2 | 3 | 4;
export type SequencePhase = Phase | 5 | 6;
export type Poll = { readonly ready: false } | { readonly ready: true; readonly value: number };

interface BaseTask {
  poll(waker: Waker): Poll;
  cancel(): boolean;
}
export interface Task extends BaseTask {
  readonly phase: Phase;
  readonly lifecycle: Lifecycle;
  signal(value: number): boolean;
}
export interface SequenceTask extends BaseTask {
  readonly phase: SequencePhase;
  readonly lifecycle: SequenceLifecycle;
  signal(index: 0 | 1, value: number): boolean;
}

type Step = (phase: number, event: number) => number;
type Effect = (phase: number, event: number) => boolean;
type Kernel<N extends string> =
  Record<`${N}_step`, Step> & Record<`${N}_wake`, Effect>;
type Direct<N extends string> = Kernel<N> & Partial<Record<`${N}_register`, never>>;
type Registered<N extends string> = Kernel<N> & Record<`${N}_register`, Effect>;
export type ReceiverKernel<N extends string> = Registered<N> & Record<N, (value: number) => number>;
export type PairKernel<N extends string> =
  Registered<N> & Record<N, (first: number, second: number) => number>;
/** TypeScript normally permits a function to ignore trailing arguments.
 * The driver dispatches on the actual arity, so a single receiver cannot
 * be used for a pair. */
export type CheckedPair<N extends string, K extends PairKernel<N>> =
  K & (Parameters<K[N]>["length"] extends 2 ? unknown : never);

export function createTask<N extends string>(
  kernel: Direct<N> & Record<N, (value: number) => number>, name: N, input: number,
): Task;
export function createTask<N extends string>(
  kernel: ReceiverKernel<N> | (Direct<N> & Partial<Record<N, never>>), name: N,
): Task;
export function createSequence<N extends string, K extends PairKernel<N>>(
  kernel: CheckedPair<N, K>, name: N,
): SequenceTask;
