# 第一百二十九章　测度拓扑的完成如何容纳各个非交换 Lp 空间

通过投影裁切已经可以描述有界算子在测度中的接近程度。下一步要问，这种接近程度是否能够定义真正的距离，是否可完成，又是否能把原来的算子加法、乘法和伴随延拓到完成以后。尤其是乘法并非测度距离的全局 Lipschitz 运算，大算子之间的乘积可能在很小的迹区域内产生巨大变化，因此需要使用测度 Cauchy 列的一致尾部控制。本章先构造一个平移不变的有界距离，并直接验证其完成上的星代数运算；随后证明每个有限指数 Lp 空间都连续且单射地嵌入这个完成。这里暂不把完成元素识别为具体无界闭算子，先独立建立代数层和拓扑层的结论。

## 129.1　测度邻域定义距离

沿用 $(M,\tau)$ 及第 128 章的 $V(\varepsilon,\delta)$。定义
$$
d_{\rm m}(x,y)=\inf\{t>0:x-y\in V(t,t)\}.
$$
集合非空：$t\ge1$ 时可取零投影，迹缺口为一。因此该距离不超过一。

**命题 129.1（测度距离）。** $d_{\rm m}$ 为 $M$ 上平移不变的度量，且 $d_{\rm m}(x_n,x)\to0$ 当且仅当 $x_n\to x$ 于测度拓扑。伴随是该度量的等距映射。

**证明。** 非负、对称及平移不变来自定义（$V$ 对取负不变）。若 $d_{\rm m}(x,y)=0$，任意 $\varepsilon,\delta>0$ 都可找到 $0<t<\min(\varepsilon,\delta)$ 使 $x-y\in V(t,t)\subset V(\varepsilon,\delta)$。于是由 (128.2)，对每个 $\varepsilon$，$d_{x-y}(\varepsilon)\le\delta$ 对所有 $\delta>0$ 成立，故其迹为零，忠实性给所有严格正阈值的尾部投影都为零。由谱演算，$|x-y|=0$，所以 $x=y$。

设 $s>d_{\rm m}(x,y)$、$t>d_{\rm m}(y,z)$，则由下确界和邻域单调性，$x-y\in V(s,s)$、$y-z\in V(t,t)$，故由加法裁切 $x-z\in V(s+t,s+t)$，于是 $d_{\rm m}(x,z)\le s+t$。让 $s,t$ 逼近各自下确界，得到三角不等式。关于收敛的等价性，一方面 $d_{\rm m}\to0$ 推出最终在每个 $V(\varepsilon,\delta)$ 内；另一方面若最终在 $V(t,t)$ 内对所有 $t>0$ 成立，就有 $d_{\rm m}\to0$。伴随的谱尾相等由第 128 章结论推出距离保持。证毕。

称序列测度有界，若对每个 $\delta>0$，存在一个有限的 $C_\delta\ge0$ 使所有序列元素均满足 $d_{x_n}(C_\delta)\le\delta$（可以取 $C_\delta>0$）。这里“有界”是整个族尾部在统一阈值下的小迹控制，不是仅仅 $d_{\rm m}(x_n,0)\le1$ 这个对所有算子成立的度量有界性。

**命题 129.2（测度 Cauchy 列的尾部有界性）。** 每个 $d_{\rm m}$ Cauchy 列 $(x_n)$ 都测度有界。

**证明。** 给 $\delta>0$，取某个 $N$ 使 $x_n-x_N\in V(1,\delta)$ 对 $n\ge N$ 成立。对 $n\ge N$，$x_N$ 在算子范数上有界，所以用 (128.3) 的加法估计
$$
x_n=(x_n-x_N)+x_N\in V(1+\|x_N\|,\delta)
$$
（可对共同裁切直接估计，因 $x_N$ 不丢投影）。对于有限个 $n<N$，用这些算子的范数最大值控制其所有尾部。于是选 $C_\delta$ 同时超过 $1+\|x_N\|$ 和这些有限个范数，并由谱尾等价得结论。证毕。

## 129.2　乘法的 Cauchy 控制

**引理 129.3（零列与测度有界列相乘）。** 若 $x_n\to0$ 在测度中，$y_n$ 测度有界，则 $x_ny_n\to0$、$y_nx_n\to0$ 在测度中。

**证明。** 任给 $\varepsilon,\delta>0$，取统一 $C\ge1$ 使 $d_{y_n}(C)\le\delta/2$ 对所有 $n$ 成立。故 $y_n\in V(C,\delta/2)$。由 $x_n\to0$，最终 $x_n\in V(\varepsilon/C,\delta/2)$。第 128 章乘法估计适用于两个次序，故 $x_ny_n,y_nx_n\in V(\varepsilon,\delta)$ 最终成立。这正是测度收敛。证毕。

**定理 129.4（乘法保持测度 Cauchy 性）。** 若 $(x_n),(y_n)$ 都为测度 Cauchy 列，则 $(x_ny_n)$ 也是测度 Cauchy 列；若 $x_n-x_n'\to0$ 和 $y_n-y_n'\to0$ 在测度中，且四列均测度 Cauchy，则 $x_ny_n-x_n'y_n'\to0$ 在测度中。

**证明。** 前者使用
$$
x_ny_n-x_ky_k=(x_n-x_k)y_n+x_k(y_n-y_k).
$$
给定 $\varepsilon,\delta>0$，由命题 129.2 选统一阈值 $C\ge1$，使全体 $x_k,y_n$ 都属于 $V(C,\delta/4)$。再由两列 Cauchy 性，最终 $x_n-x_k,y_n-y_k$ 都在 $V(\varepsilon/(2C),\delta/4)$。乘法估计使两个积均在 $V(\varepsilon/2,\delta/2)$，加法估计使总差在 $V(\varepsilon,\delta)$，故 Cauchy。

后者用同样的分解
$$
x_ny_n-x_n'y_n'=(x_n-x_n')y_n+x_n'(y_n-y_n').
$$
两个差列趋零，另外两个列由 Cauchy 性测度有界；引理 129.3 及加法邻域估计给结论。证毕。

## 129.3　完成上的拓扑星代数

令 $\mathcal M_\tau$ 为度量空间 $(M,d_{\rm m})$ 的完成。具体可用所有测度 Cauchy 列的等价类表示，两个列等价当且仅当其差趋零。$M$ 以常序列等距嵌入完成，且像稠密。

**定理 129.5（测度完成的星代数结构）。** 在 $\mathcal M_\tau$ 中规定
$$
[x_n]+[y_n]=[x_n+y_n],\quad
[x_n][y_n]=[x_ny_n],\quad
[x_n]^*=[x_n^*],
$$
以及标量乘法逐条定义。这些运算良定义，赋予 $\mathcal M_\tau$ 一个含幺完备可度量拓扑星代数结构；$M$ 为稠密星子代数。这里“拓扑星代数”的意思是加法、标量乘法、伴随及乘法连续，不声称完成度量是 Banach 代数范数。

**证明。** 加法的 Cauchy 与代表独立性由 (128.3) 加法界，伴随由命题 129.1，乘法由定理 129.4。对固定非零标量 $\lambda$，$\lambda V(\varepsilon,\delta)\subset V(|\lambda|\varepsilon,\delta)$，故标量乘法也保 Cauchy 和等价关系。代数结合、分配、星运算规则和单位由每个位置上的 $M$ 运算直接传到等价类。

还需证明完成后的运算连续。记 $\overline V(\varepsilon,\delta)$ 为 $V(\varepsilon,\delta)$ 在完成空间中的闭包。因为对 $x\in V(t,t)$ 有 $d_{\rm m}(x,0)\le t$，其闭包同样包含于闭距离球半径 $t$ 内；反向，若完成元素的距离小于 $t$，用 $M$ 中元素逼近它时最终距离均小于 $t$，故它落在 $\overline V(t,t)$。因此这些闭包和距离球互相构成局部控制。

两个完成元素若分别属于 $\overline V(\varepsilon,\delta)$ 与 $\overline V(\eta,\gamma)$，可分别用对应 $V$ 中序列逼近（完成空间可度量）。这些逼近序列都是测度 Cauchy，按完成运算定义，它们的和与积分别逼近完成元素的和与积。由 (128.3)，得到
$$
\overline V(\varepsilon,\delta)+\overline V(\eta,\gamma)
\subset\overline V(\varepsilon+\eta,\delta+\gamma),\qquad
\overline V(\varepsilon,\delta)\,\overline V(\eta,\gamma)
\subset\overline V(\varepsilon\eta,\delta+\gamma).
$$
伴随也保持这样的闭包。

若一个完成元素序列趋向某极限，它仍有命题 129.2 类似的统一尾部控制：对任意 $\delta>0$，尾部元素与极限距离充分小，落在 $\overline V(\delta/2,\delta/2)$ 加上极限的平移；而每个固定完成元素都有有限阈值的闭包控制（用其 Cauchy 代表列的命题 129.2），故由闭包加法界得到统一控制，再兼顾有限多初项。现在利用上述闭包乘法、加法界和引理 129.3 同样的误差拆分，任意两个收敛序列的乘积收敛到极限的乘积。标量乘法也类似：$\lambda_n\to\lambda$ 时 $|\lambda_n|$ 有界，对差 $\lambda_n(x_n-x)+(\lambda_n-\lambda)x$ 分别用小裁切和 $x$ 的有限阈值控制。加法和伴随的连续性由度量或上述闭包界直接得到。因空间可度量，序列连续性即连续性。证毕。

这个完成在一般含有非有界行为的代数中严格扩大了 $M$。例如交换情形中 $f_n(t)=\min(n,t^{-1})$ 在 $(0,1)$ 上形成测度 Cauchy 列：在 $t\ge1/m$ 时 $n,k\ge m$ 的两个截断相同，而异常区域的测度不超过 $1/m$。其极限不可能是有界函数，因为经典依概率极限若存在则在几乎处处意义下唯一（用三角不等式及异常测度界证明），而 $f_n$ 依概率趋向无界函数 $t^{-1}$。

## 129.4　各个 Lp 到测度完成的单射

**定理 129.6（有限指数 Lp 的连续嵌入）。** 对 $1\le p<\infty$，$M$ 的恒等包含唯一延拓为连续单射
$$
\iota_p:L^p(M,\tau)\longrightarrow\mathcal M_\tau.
$$
取 $\iota_\infty$ 为原代数包含。当 $1/r=1/p+1/q\le1$ 时，前面定义的乘法满足
$$
\iota_r(xy)=\iota_p(x)\iota_q(y).
$$

**证明。** 由非交换 Markov 不等式，$p$ 范数 Cauchy 列必为测度 Cauchy 列，且 $p$ 范数等价列测度等价，故可用代表列定义连续线性 $\iota_p$。例如给 $\varepsilon,\delta>0$，$\|a\|_p^p\le\delta\varepsilon^p$ 时 $a\in V(\varepsilon,\delta)$，所以通过代表列逼近可得到完成空间中同样的闭包控制，保证连续性。

单射性需要额外证明，因为测度拓扑比 $p$ 范数弱。设 $(x_n)$ 为 $p$ 范数 Cauchy 列且测度趋零。固定 $k$，给 $\varepsilon,\delta>0$，最终有投影 $e_n$ 使 $\|x_ne_n\|\le\varepsilon$、$\tau(1-e_n)\le\delta$。利用第 123 章乘积 Hölder 的无穷端点及 $\tau(1)=1$，
$$
\begin{aligned}
\|x_k-x_n\|_p
&\ge \|(x_k-x_n)e_n\|_p\\
&\ge \|x_k e_n\|_p-\|x_ne_n\|_p\\
&\ge \|x_k\|_p-\|x_k(1-e_n)\|_p-\varepsilon\\
&\ge \|x_k\|_p-\|x_k\|_\infty\delta^{1/p}-\varepsilon .
\end{aligned}
$$
最后用 $\|1-e_n\|_p=\tau(1-e_n)^{1/p}$。先取 $n\to\infty$ 的下极限，再让固定 $k$ 下的 $\delta,\varepsilon\downarrow0$，得
$$
\|x_k\|_p\le\liminf_{n\to\infty}\|x_k-x_n\|_p.
$$
而 $(x_n)$ 在 $p$ 范数中 Cauchy，因此右端随 $k\to\infty$ 趋零。这证明列在 $L^p$ 中也代表零，故 $\iota_p$ 单射。

最后对 $x,y$ 分别使用 $M$ 中的范数 Cauchy 代表列（指数无穷时可用对应有界算子的常序列）。其乘积按定理 123.5 及定理 129.5 都由同一个乘积列表示，故乘法相容。证毕。

此单射表示不依赖假定 $L^p$ 已经是某一群无界算子。它说明各个完成空间可以在共同的测度代数里比较元素和乘法；下一步仍可独立研究测度完成与具体的闭隶属算子之间的对应。

## 习题

[查看本章题解](SOLUTIONS.md#第一百二十九章)

<div data-mb-exercise="ch129-ex01">

**练习 129.1（距离的界与近似小投影）。** 若 $e$ 为迹 $t$ 的非零投影且 $a=\lambda e$，其中 $\lambda\ne0$，计算 $d_{\rm m}(a,0)$。用谱尾等价证明结果。

</div>

<div data-mb-exercise="ch129-ex02">

**练习 129.2（测度有界并非范数有界）。** 在交换概率代数中，证明 $x_n=n1_{[0,1/n]}$ 的族测度有界，却不在算子范数中有界；直接用引理 129.3 说明 $x_n^2\to0$ 在测度中成立。

</div>

<div data-mb-exercise="ch129-ex03">

**练习 129.3（无界函数由测度完成表示）。** 在 $[0,1]$ 上，令 $f(t)=t^{-1/3}$（忽略零点）、$f_n=\min(f,n)$。证明它们形成测度 Cauchy 列，并判断这个完成元素是否属于 $L^2$ 与 $L^3$。对 $L^3$ 的否定请用单射证明中的思路或标量截断估计，而不能仅假设完成元素已有无界算子表示。

</div>

<div data-mb-exercise="ch129-ex04">

**练习 129.4（各 Lp 的兼容包含）。** 对 $1\le p\le q<\infty$，由归一迹范数比较构造连续映射 $L^q\to L^p$，并利用测度完成的单射证明该映射也是单射，且两个嵌入在 $\mathcal M_\tau$ 中一致。

</div>

<div data-mb-exercise="ch129-ex05">

**练习 129.5（乘积收敛的共同阈值）。** 设两列测度 Cauchy $x_n,y_n$，给 $\varepsilon,\delta>0$，重述定理 129.4 中选择统一阈值 $C$ 和最终 Cauchy 邻域的步骤，要求明确每一项积和两项之和的两个参数。为何不能假设两列在算子范数下统一有界？

</div>
