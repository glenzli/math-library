# 第九十八章　不同 Hilbert 模之间的 Fredholm 指数怎样定义

前面为标准无限列模上的 Fredholm 算子建立了有限坐标增广，但实际应用中往往需要把一个投影所切出的模映到另一份投影所切出的模。这两个模可能不相同，也未必带有可供直接截断的标准坐标。我们将以两个模之间的秩一算子作为紧性概念，并证明只要有一个模紧误差意义下的参数逆，就仍然可以添加有限自由模使算子变成满射。如此可将原来的投射核指数推广到真正不同的模之间，而无需先假设这些模具有同一个坐标模型。

## 98.1　不同模之间的紧算子理想

设 $\mathcal A$ 为非零含幺 $C^*$ 代数，$E,F$ 为 Hilbert $\mathcal A$ 模。用 $\mathcal L(E,F)$ 表示两模之间的可伴随算子。对 $x\in F,y\in E$ 定义
$$
\theta_{x,y}:E\to F,\qquad z\mapsto x\langle y,z\rangle.
$$
其范数不超过 $\|x\|\|y\|$，伴随为 $\theta_{y,x}$（方向相反）。记 $\mathcal K(E,F)$ 为这类秩一算子的闭线性张成。

**命题 98.1（跨模的理想性质）。** 若 $K\in\mathcal K(E,F)$、$R\in\mathcal L(F,G)$、$S\in\mathcal L(D,E)$，则 $RK\in\mathcal K(E,G)$、$KS\in\mathcal K(D,F)$，且 $K^*\in\mathcal K(F,E)$。这里 $D,G$ 是任意 Hilbert $\mathcal A$ 模。

**证明。** 对秩一算子，直接计算 $R\theta_{x,y}=\theta_{Rx,y}$，$\theta_{x,y} S=\theta_{x,S^*y}$，且伴随交换两向量。有限线性组合与算子范数极限保持这些包含关系，从而得到结论。

因此可以在同一个源和目标方向上比较两个可伴随算子，称它们模紧相等，若差属于 $\mathcal K(E,F)$。这种相等关系与可定义的合成和伴随相容。也可以将跨模算子作为 $E\oplus F$ 上矩阵的一块理解，其紧性正好等价于此块嵌入后的模紧性：对秩一的两个嵌入向量及角的压缩直接检查，再取闭包即可。

称 $T\in\mathcal L(E,F)$ 为 Fredholm，若存在 $S\in\mathcal L(F,E)$ 满足
$$
ST-1_E\in\mathcal K(E),\qquad TS-1_F\in\mathcal K(F).
$$
因为这次源和目标未必相同，不能直接把 $T$ 视作单个代数商中的可逆元，不过其参数逆关系仍然有明确意义。若两个 Fredholm 算子可合成，参数逆的反向复合由命题 98.1 直接给出复合的参数逆。

## 98.2　没有标准截断时的有限增广

**定理 98.2（一般 Hilbert 模的有限增广）。** 若 $T:E\to F$ 为 Fredholm，则存在 $m\ge0$ 和可伴随 $B:\mathcal A^m\to F$，使
$$
R=(T,B):E\oplus\mathcal A^m\longrightarrow F
$$
满射，且 $\ker R$ 的正交投影为模紧。特别地，$\ker R$ 是有限生成投射 Hilbert 模。

**证明。** 若 $F=0$，参数逆关系直接给 $1_E\in\mathcal K(E)$，取空增广即可，核为 $E$ 且满足所述性质。以下设 $F\ne0$，记 $S$ 为参数逆。

首先在 $\mathcal L(F)/\mathcal K(F)$ 中，$TT^*$ 的像正且可逆（若该商是零代数，直接在下一步取任意正下界参数）。确实用跨模理想性质有
$$
TT^*S^*S=T(ST)^*S\equiv TS\equiv1_F,\qquad
S^*STT^*=S^*(ST)T^*\equiv S^*T^*\equiv1_F ,
$$
其中 $\equiv$ 为模紧相等。因此若商非零，可取 $\delta>0$ 使 $TT^*$ 的商像不小于 $\delta$ 倍商单位；若商整个为零，则 $\mathcal K(F)=\mathcal L(F)$，任选 $\delta>0$ 即可进行以下构造。

令 $k=f(TT^*)$，其中 $f(t)=\max(\delta-t,0)$。由商中函数演算，$k$ 为正模紧算子，并且 $TT^*+k\ge\delta 1_F$。因为正平方根 $k^{1/2}$ 也模紧（函数在零点为零），可用有限秩一和 $Z=\sum_{i=1}^m\theta_{x_i,y_i}$ 范数逼近它。由乘积的范数连续性，可令
$$
\|ZZ^*-k\|<\delta/2.
$$
取两份有限行算子 $A,C:\mathcal A^m\to F$，分别将标准列送为 $x_i,y_i$，则 $Z=AC^*$，所以
$$
ZZ^*=AC^*CA^*=BB^*,\qquad
B=A(C^*C)^{1/2}.
$$
由此 $h=RR^*=TT^*+BB^*\ge(\delta/2)1_F$，引理 88.1 给 $R$ 满射，且核的正交投影为 $e=1-R^*h^{-1}R$。

现在证明 $e$ 模紧。由于 $B$ 来自有限列模，它与其伴随均为有限秩一和；因此 $e$ 中至少一侧为有限列模的块都是模紧。剩余的 $E$ 到 $E$ 块为 $D_E=1_E-T^*h^{-1}T$。由
$$
Sh-T^*=(ST-1_E)T^*+SBB^*
$$
知左侧属于 $\mathcal K(F,E)$，右乘 $h^{-1}$ 给 $S-T^*h^{-1}$ 模紧。故
$$
D_ES=S-T^*h^{-1}TS
=(S-T^*h^{-1})+T^*h^{-1}(1_F-TS)
$$
也模紧。再右乘 $T$ 得 $D_EST$ 模紧；且 $ST-1_E$ 模紧，所以 $D_E=D_EST-D_E(ST-1_E)$ 也是模紧。于是所有块模紧，故 $e\in\mathcal K(E\oplus\mathcal A^m)$。命题 88.3 遂给核的有限生成投射结构。

这个证明只使用一般模紧算子的有限秩一逼近，而未假设 $E,F$ 有标准坐标或可数生成。实际上，对任意已选满射增广 $(T,B)$，由于有限列模使 $BB^*$ 模紧，上述关于核投影的证明仍成立，只有构造增广的正则化步骤不再需要。

## 98.3　跨模 Fredholm 指数及其基本稳定性

按第八十九章给有限生成投射模的 $K_0(\mathcal A)$ 类的定义，对任意跨模 Fredholm $T$，选定理 98.2 的有限增广并令
$$
\operatorname{ind}_{\mathcal A}(T:E\to F)
=[\ker(T,B)]-[\mathcal A^m].
$$

**定理 98.3（跨模 Fredholm 指数）。** 以上指标与有限增广的选择无关。它保持于紧扰动、连续 Fredholm 路径及源目标酉模同构之下，并满足块直和的加法与复合的加法公式。

**证明。** 逐项检查第八十九章与第九十章的论证所用到的假设即可推广；以下写出关键的核同构，说明它们不依赖标准模。

对两个增广 $R_1=(T,B_1)$、$R_2=(T,B_2)$，选 $R_1$ 的可伴随右逆 $Q_1$（若目标为零，取零映射即可）。合并增广的核由
$$
(k,b)\mapsto(k-Q_1B_2 b,b)
$$
与 $\ker R_1\oplus\mathcal A^n$ 代数同构，其中 $n$ 为第二个增广大小。该映射的逆为 $(x,b)\mapsto(x+Q_1B_2b,b)$，核关系恰保证这两式落在对应的模中。交换两个增广得到另一分解，故两形式差相同。这正是定理 89.1 的论证，对源模没有标准坐标要求。

对固定源目标的连续 Fredholm 路径，可在某参数附近固定一个满射增广 $R=(T,B)$；若目标非零，$RR^*$ 正可逆的开放性保证近邻仍满射，核投影 $1-R^*(RR^*)^{-1}R$ 范数连续。选近邻使投影距离小于一，由引理 17.1 给酉等价，指数局部不变。当目标为零，所有算子均为零且核为固定源模，结论直接成立。紧扰动之直线路径均 Fredholm，由参数逆和跨模理想性质即可见，故指数不变。源目标酉同构 $U:E\to E'$、$V:F\to F'$ 将 $T$ 变为 $VTU^*$，满射增广变为 $(VTU^*,VB)$，核通过 $U\oplus1$ 酉同构，故类不变。

块直和情形，两个增广满射的直和也是满射，源中的有限自由坐标合并即可，核是两个增广核的直和，所以指数相加。

最后，若 $T:E\to F$、$U:F\to G$ 都 Fredholm，取满射增广 $R_T=(T,B_T)$ 和 $R_U=(U,B_U)$，则 $R_U\circ(R_T\oplus1)$ 为复合 $UT$ 的满射增广。由 $R_T$ 的右逆 $Q_T$（目标零时同样取零）可得代数同构
$$
\ker R_T\oplus\ker R_U\to\ker\bigl(R_U(R_T\oplus1)\bigr),\qquad
(k,(y,b))\mapsto(k+Q_Ty,b).
$$
逆为 $(x,b)\mapsto(x-Q_TR_Tx,(R_Tx,b))$。各核有限生成投射，取类并减去合并自由增广的类就得到 $\operatorname{ind}(UT)=\operatorname{ind}(T)+\operatorname{ind}(U)$。

跨模指数也适用于有限投射模之间的全部可伴随算子：此时所有恒等均模紧，取零参数逆即可满足 Fredholm 条件。这为下一章的偶 Fredholm 模压缩配对提供最简单的检验例子。

## 习题

[查看本章题解](SOLUTIONS.md#第九十八章)

<div data-mb-exercise="ch98-ex01">

**练习 98.1（有限列之间的紧性）。** 若 $E=\mathcal A^m$、$F$ 为任意 Hilbert 模，证明所有 $B\in\mathcal L(E,F)$ 都属于 $\mathcal K(E,F)$，并解释反方向 $\mathcal L(F,E)$ 的结论。

</div>

<div data-mb-exercise="ch98-ex02">

**练习 98.2（不同有限投射模之间的指数）。** 若 $E,F$ 都有限生成投射，证明任意 $T\in\mathcal L(E,F)$ Fredholm，且 $\operatorname{ind}(T)=[E]-[F]$。可先用零算子作紧扰动，再选择 $F$ 的有限框架作为增广。

</div>

<div data-mb-exercise="ch98-ex03">

**练习 98.3（增加一个有限输出块）。** 令 $E=H_\mathcal A$、$F=H_\mathcal A\oplus\mathcal A^m$，取 $T:E\to F$ 为 $x\mapsto(x,0)$。写出 Fredholm 参数逆，计算增广核与指数。

</div>

<div data-mb-exercise="ch98-ex04">

**练习 98.4（非标准模上的投影包含）。** 若 $E,F$ 为任意模且 $V:E\to F$ 可伴随、$V^*V=1_E$，$1_F-VV^*$ 模紧，证明 $V$ Fredholm，求指数。

</div>

<div data-mb-exercise="ch98-ex05">

**练习 98.5（跨模全为零的边界条件）。** 令 $0_E:E\to0$ 为零算子。证明它 Fredholm 当且仅当 $E$ 有限生成投射，并在这种情况下求其指数。为什么这与两个标准无限列模之间的零算子不 Fredholm 不矛盾？

</div>
