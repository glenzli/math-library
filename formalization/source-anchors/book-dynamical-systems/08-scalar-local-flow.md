# #h-0463e129f32f69c4 最大局部流的定义域与连续限制

本页登记《动力系统与遍历理论》第三章冻结对象。

命题 #h-25fc0b1878458ca7（解族的定义域与连续性）：设 $I$ 是非空开区间，$f:I\to\mathbb R$ 为 $C^1$，或 $I=\mathbb R$ 且 $f$ 全局 Lipschitz。最大解族的定义域 $D=\{(t,a)\in\mathbb R\times I:t\in J_a\}$ 在该乘积空间开，且 $\Phi:D\to I$，$\Phi(t,a)=x_a(t)$ 联合连续。

命题 #h-a4f80cbdf06277a9（由方程得到流或半流）：在上述条件下取非空状态集 $X\subseteq I$，时间集 $T=\mathbb R$ 或 $[0,\infty)$。若对每个 $a\in X$ 有 $T\subseteq J_a$ 且对每个 $t\in T$ 有 $x_a(t)\in X$，则解族限制为 $T\times X\to X$ 的连续流或连续半流。
