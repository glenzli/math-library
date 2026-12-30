# Approximation theory — Ch.69 actual noisy derivative minimax logarithmic rate

Fixed revision 37c3c1b29ead8fc126872ee508b73188422f7a03. Lean 4.29.1, Mathlib 5e932f97. Independent source lines74–97 and paired ex4, genuine all algorithms output arbitrary functions (not a regularity-restricted subclass), true derivative, finite/full real-axis data, exact two-point lower and actual stable lowpass upper. Ex5 and source line99 finite sampling sine lower remain unclaimed. No shared entry change.

- 74–97 theorem h-4282e50ac17f4f6a: 实际任意实轴输出算法的 minimax 导数误差：噪声下界 e^(−a)·2^(−r)·δ(1+L)^r；充足采样 N≥3 max(1,⌊L⌋) 的显式上界 A_ar(2^r+1)δ(1+L)^r。对整实轴带噪数据同样成立下界；r=0 还原 δ。 真实复 pClass、离散 ZMod 观测与任意实轴函数输出、任意整实轴观测、ENNReal 真实 worst/sup 与 inf；同数据两点论证及真实滤波算法。仅74–97的独立噪声率与充分采样双界，不计99行正弦采样下界。
- 121–125 exercise h-4565c5bb36ee23a1: 真实指数见证 f_k 与 −f_k 同为先验且可给零数据，实轴任意阶导数模恰 M exp(−ak)k^r；max(1,ceil L) 全部参数范围及明确常数；max(1,floor L) 上界匹配。 配答3771–3775的真实两点不可辨识由同模块严格 minimax 论证，真实见证闭带类、实轴噪声界、真导数范数、ceil/floor 所有不等式及显式常数，真实数据 gD 在充分采样条件达到上界。
