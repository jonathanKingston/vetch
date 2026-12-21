import type {
  CheckedPair, Lifecycle, PairKernel, Phase, ReceiverKernel, SequenceLifecycle, SequencePhase,
} from "./driver.mjs";

export type Start = (signal: AbortSignal) => number | PromiseLike<number>;
interface Handle {
  readonly result: Promise<number>;
  cancel(): boolean;
}
export interface Operation extends Handle {
  readonly phase: Phase;
  readonly lifecycle: Lifecycle;
}
export interface SequenceOperation extends Handle {
  readonly phase: SequencePhase;
  readonly lifecycle: SequenceLifecycle;
}

export function fromPromise<N extends string = "controlled">(
  kernel: ReceiverKernel<NoInfer<N>>, start: Start, name?: N,
): Operation;
export function afterTimer<N extends string = "controlled">(
  kernel: ReceiverKernel<NoInfer<N>>, milliseconds: number, input: number, name?: N,
): Operation;
export function fetchLength<N extends string = "controlled">(
  kernel: ReceiverKernel<NoInfer<N>>, url: string | URL | Request, name?: N,
): Operation;
export function fromSequence<K extends PairKernel<"sequence">>(
  kernel: CheckedPair<"sequence", K>, first: Start, second: Start,
): SequenceOperation;
export function fromSequence<N extends string, K extends PairKernel<N>>(
  kernel: CheckedPair<N, K>, first: Start, second: Start, name: N,
): SequenceOperation;
