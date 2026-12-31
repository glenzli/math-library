# #h-9ebe056a1a6e27c3 Kelvin 软弹簧的有限时间极限与长时平台

习题 #h-799f2b8818f2bb42（把支路的弹簧变软）。 模型只含一个 Kelvin–Voigt 支路，黏度 $\eta>0$ 固定，弹簧模量 $E>0$ 可变。记蠕变柔量为 $J_E$。证明当 $E\downarrow 0$ 时，$J_E(t)$ 在每个有限区间 $[0,T]$ 上一致趋于 $t/\eta$，但在 $[0,\infty)$ 上并不一致收敛。比较正模量时的长期行为与极限曲线的长期行为。

解答 #h-ae6dbe6414359f2c（对应 @h-799f2b8818f2bb42）。 由命题 4.2，取 $J_0=0$、$w=1/E$、$\tau=\eta/E$，得
$$
J_E(t)=\frac{1-e^{-Et/\eta}}{E}
=\frac1\eta\int_0^t e^{-Es/\eta}\,ds.
$$
对 $x\ge 0$，有 $0\le 1-e^{-x}=\int_0^x e^{-u}\,du\le x$。所以
$$
0\le \frac{t}{\eta}-J_E(t)
=\frac1\eta\int_0^t(1-e^{-Es/\eta})\,ds
\le \frac{Et^2}{2\eta^2}.
$$
在 $[0,T]$ 上，误差至多为 $ET^2/(2\eta^2)$，随 $E\downarrow 0$ 趋于零，故收敛一致。

对每个固定的 $E>0$，$J_E(t)$ 不超过 $1/E$，而 $t/\eta$ 随 $t$ 无界增长。因此在整个半轴上，误差对每个 $E>0$ 都是无界的，不可能一致收敛。正模量模型有平台 $1/E$；极限曲线没有平台。它正是去掉弹簧后的黏壶柔量：在恒定应力 $\sigma_*$ 下，$\eta\dot\varepsilon=\sigma_*$ 从零初值给出 $\varepsilon(t)=\sigma_*t/\eta$。
