# 第一百三十七章 Hilbert 非扩张映射、不动点存在与隐式锚定强收敛

前两章用非紧性指标建立了不同于 Schauder 定理的不动点存在性条件。本章考虑非扩张映射仅要求距离不增加，其像未必相对紧，也不要求非紧性严格下降。利用 Hilbert 空间的内积结构，可从弱收敛及残差趋零推出不动点性质，并通过带固定锚点的压缩映射构造不动点。进一步证明隐式近似强收敛于锚点在不动点集上的度量投影。

## 137.1 非扩张映射的不动点集合

设 $H$ 为实 Hilbert 空间（复空间可用内积实部作为实 Hilbert 内积），$C\subset H$ 非空、闭、凸，$T:C\to C$ 非扩张：
$$
\|Tx-Ty\|\le\|x-y\|\quad(x,y\in C).
$$
记 $\operatorname{Fix}(T)=\{x\in C:Tx=x\}$，由 $T$ 的 Lipschitz 连续性和 $C$ 的闭性，不动点集在 $H$ 中为闭集。若有两个不动点 $p,q$，取 $z=(1-\lambda)p+\lambda q$、$0\le\lambda\le1$，利用非扩张性
$$
\|Tz-p\|\le\|z-p\|=\lambda\|p-q\|,\qquad
\|Tz-q\|\le(1-\lambda)\|p-q\|.
$$
由 Hilbert 空间范数的平方恒等式，对任意 $v$
$$
(1-\lambda)\|v-p\|^2+\lambda\|v-q\|^2
=\|v-z\|^2+\lambda(1-\lambda)\|p-q\|^2 .
$$
取 $v=Tz$ 并用两距离上界，左边至多 $\lambda(1-\lambda)\|p-q\|^2$，所以 $\|Tz-z\|=0$。因此非空不动点集为闭凸集；对任意 $a\in H$ 都有唯一的度量投影 $P_Fa$（$F=\operatorname{Fix}(T)$），由 Hilbert 投影定理知
$$
\langle a-P_Fa,p-P_Fa\rangle\le0,\qquad p\in F.
$$

## 137.2 I−T 在零处的半闭性

**引理。** 若 $x_n\in C$、$x_n\rightharpoonup x$ 且 $\|x_n-Tx_n\|\to0$，那么 $x\in C$ 且 $Tx=x$。

闭凸集在 Hilbert 空间弱闭（若 $x\notin C$，可用连续线性泛函将该点与 $C$ 分离），所以 $x\in C$。令 $\epsilon_n=\|x_n-Tx_n\|$，利用非扩张性，
$$
\|x_n-Tx\|\le\epsilon_n+\|Tx_n-Tx\|
\le\epsilon_n+\|x_n-x\|.
$$
弱收敛列有界，对上述不等式两端平方得
$$
\|x_n-Tx\|^2-\|x_n-x\|^2\le
2\epsilon_n\|x_n-x\|+\epsilon_n^2\longrightarrow0.
$$
而由内积展开，左边等于
$$
\|x-Tx\|^2+2\langle x_n-x,x-Tx\rangle\longrightarrow\|x-Tx\|^2 .
$$
从而 $x=Tx$。此性质称为 $I-T$ 在零处的半闭性（demiclosedness）原则，即若 $x_n\rightharpoonup x$ 且 $(I-T)x_n\to0$ 于范数，则 $(I-T)x=0$。不需要 $T$ 关于弱拓扑连续。事实上，在实 Hilbert 空间 $\ell^2$ 上取 $T(x)=\|x\|e_1$，由反三角不等式知其非扩张；标准正交列 $e_n\rightharpoonup0$，而 $Te_n=e_1$ 恒定，不弱收敛于 $T0=0$。

以下还将使用 Hilbert 空间的有界列存在弱收敛子列。可用反身性与弱序列紧性定理，也可以在此直接证明：任一给定序列的闭线性张成空间可分，取可数正交基，对一切坐标作有界列的对角抽取得收敛子列；Bessel 不等式给坐标极限对应一个同样有界范数的向量，再由有限坐标逼近及全序列统一范数界推出在闭张成空间中的弱收敛（有限维情形只需有限个坐标）。因为该子空间的弱拓扑与从 $H$ 诱导的弱拓扑相同，或直接把任意测试向量投影到该子空间，这就给出 $H$ 中的弱收敛。故非可分 Hilbert 空间中同样成立。

## 137.3 有界闭凸集上的不动点存在定理

**定理。** 若 $C$ 进一步有界，则连续非扩张自映射 $T$ 有不动点。

取任意锚点 $a\in C$。对 $0<t<1$，定义
$$
T_t(x)=t a+(1-t)Tx.
$$
因为 $C$ 凸，$T_t$ 为 $C$ 的自映射；其 Lipschitz 常数不超过 $1-t<1$。$C$ 闭且位于完备空间中，故 由 Banach 压缩映射原理得唯一 $x_t\in C$ 满足
$$
x_t=t a+(1-t)Tx_t.
$$
由 $x_t-Tx_t=t(a-Tx_t)$，$C$ 的有界性给出 $\|x_t-Tx_t\|\le t\operatorname{diam}C$。取任意 $t_n\downarrow0$，有界列 $x_{t_n}$ 有弱收敛子列；其残差趋零，由上一节半闭性引理知弱极限为不动点。此为 Hilbert 空间中的 Browder–Göhde–Kirk 型不动点存在定理，不要求映射紧、凝聚或严格降低每个非零距离。若 $C$ 无界，此存在性论证不能直接使用；例如全实线的平移 $T(x)=x+1$ 非扩张却无不动点。

## 137.4 隐式近似的强投影收敛

设 $C$ 不一定有界，但假定 $F=\operatorname{Fix}(T)\ne\varnothing$。取 $a\in C$，定义上述压缩映射的唯一不动点 $x_t=t a+(1-t)Tx_t$。固定 $p\in F$，由非扩张性得，
$$
\|x_t-p\|\le t\|a-p\|+(1-t)\|x_t-p\|,
$$
故 $\|x_t-p\|\le\|a-p\|$，隐式近似族有界。由三角不等式及非扩张性，$\|a-Tx_t\|\le\|a-p\|+\|Tx_t-Tp\|\le2\|a-p\|$，因而 $\|x_t-Tx_t\|=t\|a-Tx_t\|\le2t\|a-p\|\to0$。对任意参数序列 $t_n\to0$（$0<t_n<1$），有界性保证对应近似序列有弱收敛子列，且任一此类弱极限由半闭性属于 $F$。下面证明
$$
\boxed{x_t\longrightarrow P_Fa\quad\text{于范数，当 }t\downarrow0.}
$$
记 $p=P_Fa$。将隐式方程两端减去 $p$，再与 $x_t-p$ 取内积，
$$
\|x_t-p\|^2
=t\langle a-p,x_t-p\rangle+(1-t)\langle Tx_t-p,x_t-p\rangle
\le t\langle a-p,x_t-p\rangle+(1-t)\|x_t-p\|^2 .
$$
因 $t>0$，得
$$
\|x_t-p\|^2\le\langle a-p,x_t-p\rangle.
$$
反设存在 $t_n\downarrow0$ 且 $\|x_{t_n}-p\|\ge\epsilon>0$，由有界性提取弱收敛子列，极限 $q$ 属于 $F$。右端内积沿该子列收敛于 $\langle a-p,q-p\rangle\le0$（投影变分不等式）。而左端至少 $\epsilon^2$，矛盾。因此隐式近似在参数趋零时强收敛于投影点。该证明不需要知道 $F$ 是否有界，只需它非空和闭凸。下一章考察显式平均与锚定迭代的收敛性。

## 习题

<div data-mb-exercise="ch137-ex01">

证明非扩张映射的不动点集为闭凸集（允许为空），并说明 Hilbert 投影变分不等式如何用于非空情形。

</div>
<div data-mb-exercise="ch137-ex02">

证明 $I-T$ 在零处的半闭性原则，解释闭凸定义域的弱闭性在证明中的作用。

</div>
<div data-mb-exercise="ch137-ex03">

利用严格收缩近似证明非空有界闭凸集上的非扩张自映射存在不动点。

</div>
<div data-mb-exercise="ch137-ex04">

当不动点集非空而定义域不必有界时，证明隐式 $x_t$ 有界、残差趋零并强收敛到 $P_Fa$。

</div>
<div data-mb-exercise="ch137-ex05">

令 $T$ 为 Hilbert 闭线性子空间 $M$ 的正交投影，$C=H$。求隐式 $x_t$ 的精确公式及其到 $P_Ma$ 的距离。

</div>

[本章习题解答](SOLUTIONS.md#第一百三十七章)
