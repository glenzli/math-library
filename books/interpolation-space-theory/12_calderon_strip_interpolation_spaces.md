# 第十二章　用一条解析路径装下两个端点：Calderón 复插值

知道算子在两个范数下都受控制，还不等于知道什么对象应当属于中间空间。[第七章](07_three_lines_and_riesz_thorin_interpolation.md)为具体函数配过复条带上的标量函数；本章让整条路径取值于一个 Banach 空间。中间点是路径命中的值，范数则是所有能命中它的路径中最小的边界代价。两条边界允许用不同的范数计价。

## 12.1　先决定一条路径在哪里取值

令 $A_0,A_1$ 是连续嵌入同一个 Hausdorff 拓扑向量空间的复 Banach 空间。这叫一个**相容对**。用
$$
A_\Sigma=A_0+A_1,\qquad
\|a\|_\Sigma=\inf_{a=a_0+a_1}
\bigl(\|a_0\|_{A_0}+\|a_1\|_{A_1}\bigr).
$$
这是 Banach 空间：$A_0\times A_1$ 的和范数使其完备；映射 $(a_0,a_1)\mapsto a_0+a_1$ 到共同空间连续，其核因共同空间 Hausdorff 而闭。按该封闭子空间取商，商范数正好是上式。每个端点都以范数不超过一的方式嵌入 $A_\Sigma$。同一对象在端点之一或两者里出现时，用的都是这个共同空间中的同一个元素。

设 $S=\{z\in\mathbb C:0\le\operatorname{Re}z\le1\}$。把满足以下条件的路径称为允许的条带路径 $F$：

- $F:S\to A_\Sigma$ 连续而有界，在内部按 Banach 空间范数全纯。
- 对 $j=0,1$，$F(j+it)$ 落在 $A_j$，且关于实数 $t$ 在 $A_j$ 范数下连续而有界。

允许路径组成线性空间 $\mathcal F$，令
$$
\|F\|_{\mathcal F}=\max_{j=0,1}\ \sup_{t\in\mathbb R}\|F(j+it)\|_{A_j}.
$$
对 $0<\theta<1$，定义
$$
[A_0,A_1]_\theta=\{F(\theta):F\in\mathcal F\},\qquad
\|a\|_\theta=\inf_{F(\theta)=a}\|F\|_{\mathcal F}.
\tag{12.1}
$$
这一路线始于 [Calderón 的原论文](https://www.impan.pl/en/publishing-house/journals-and-series/studia-mathematica/all/24/2/95688/intermediate-spaces-and-interpolation-the-complex-method)。若采用额外要求边界路径在 $|t|\to\infty$ 按端点范数趋零的版本，所得范数相同：将任一 $F$ 换成 $e^{\varepsilon(z-\theta)^2}F(z)$，它保留 $F(\theta)$，使边界趋零，并且把代价放大至多 $e^{\varepsilon\max\{\theta^2,(1-\theta)^2\}}$ 倍。令 $\varepsilon\downarrow0$ 即得两种下确界相同。

## 12.2　为什么下确界真给出完备范数

**命题 12.1（条带空间与取值）。** $\mathcal F$ 按其边界范数是 Banach 空间；(12.1) 也是 Banach 空间，并且 $\|a\|_\Sigma\le\|a\|_\theta$。

**证明。** 对任一 $A_\Sigma$ 对偶单位球内的连续线性泛函 $\lambda$，将第七章的三线引理用于 $\lambda(F(z))$。两条边界上，因为 $\|a\|_\Sigma\le\|a\|_{A_j}$，该标量函数的模至多 $\|F\|_{\mathcal F}$。用 Hahn–Banach 将沿 $\lambda$ 的界还原成范数，得到
$$
\sup_{z\in S}\|F(z)\|_\Sigma\le\|F\|_{\mathcal F}.
\tag{12.2}
$$
这既排除了边界范数为零但内部不为零，也为完备性提供了整条带上的收敛。若 $F_n$ 在 $\mathcal F$ 中 Cauchy，由 (12.2) 在 $S$ 上一致收敛到一个连续有界的 $A_\Sigma$ 值函数 $F$。在任一内部小圆上可以把范数一致收敛代入 Cauchy 积分公式；Banach 值公式由标量公式经连续线性泛函分离点而得，展开分母即可读出局部幂级数，所以 $F$ 在内部全纯。在各边界，$F_n$ 又按端点范数一致收敛到连续有界函数；由端点到和空间的连续性，这正是同一 $F$ 的边界。因而 $F_n\to F$ 也在 $\mathcal F$ 范数下成立。

由 (12.2)，取值 $F\mapsto F(\theta)$ 到 $A_\Sigma$ 连续，其核闭。商 $\mathcal F/\ker(\operatorname{ev}_\theta)$ 与取值像按 (12.1) 等距，故中间空间完备；对 (12.2) 右侧取下确界也得所要的嵌入界。

一维时可以当场算出 (12.1)。令两端点都是 $\mathbb C$，只是范数分别为 $\alpha_0|a|$ 和 $\alpha_1|a|$，其中 $\alpha_0,\alpha_1>0$。标量三线引理给任意 $F(\theta)=a$ 的代价下界 $\alpha_0^{1-\theta}\alpha_1^\theta|a|$。路径
$$
F(z)=a\,(\alpha_0/\alpha_1)^{z-\theta},
$$
在两条边界上的带权范数恰等于这一下界，因此中间权重是几何平均，不是两个范数的算术平均。这里的正底幂按实对数定义。

## 12.3　算子怎样随路径一起走

**定理 12.2（精确算子界）。** 设 $(B_0,B_1)$ 是另一相容对，$T:A_\Sigma\to B_0+B_1$ 是线性映射，且 $T:A_j\to B_j$ 的范数不超过 $M_j$。则
$$
\|Ta\|_{[B_0,B_1]_\theta}
\le M_0^{1-\theta}M_1^\theta\,\|a\|_{[A_0,A_1]_\theta}.
\tag{12.3}
$$

**证明。** 由和空间的分解取下确界，$T$ 在两个和空间之间有界，其范数不超过 $\max(M_0,M_1)$。因此 $TF$ 满足和空间的连续与全纯条件，其边界也满足相应端点条件。若 $M_0,M_1>0$，改用
$$
G(z)=(M_0/M_1)^{z-\theta}\,T F(z).
$$
有 $G(\theta)=TF(\theta)$，而两条边界原本不同的放大率都被调整为同一上界 $M_0^{1-\theta}M_1^\theta$。于是 $\|G\|_{\mathcal F(B_0,B_1)}\le M_0^{1-\theta}M_1^\theta\|F\|_{\mathcal F(A_0,A_1)}$，对 $F$ 取下确界即得 (12.3)。若某个 $M_j=0$，先用 $M_j+\varepsilon$ 为两个端点上界，再令 $\varepsilon$ 下降到零。

如果起初只给两端的限制算子，两者须在交空间上相同，才能用 $T(a_0+a_1)=T_0a_0+T_1a_1$ 定义同一映射：任意两种拆分之差是一对互相抵消的交空间元素。没有这个一致性，根本没有一个可以沿路径作用的 $T$。[下一章](13_complex_interpolation_of_weighted_sequences.md)将用同一构造精确计算一般加权序列的中间范数。

## 12.4 从条带的两条边得到同一个逼近元

给出插值空间的显式公式后，往往希望先对同时属于两个端点的元素做计算，再取极限。这里要控制的是插值范数内的逼近。和空间中的收敛本身太弱，边界路径才决定中间的逼近代价。

**定理 12.3（交空间在复插值空间中稠密）。** 对第 12.1 节的相容复 Banach 对 $(A_0,A_1)$ 与 $0<\theta<1$，$A_0\cap A_1$ 在 $[A_0,A_1]_\theta$ 中按插值范数稠密。这里不要求交空间已在任一原端点中稠密。

**证明。** 对 $a=F(\theta)$，先令 $H(z)=e^{(z-\theta)^2}F(z)$。这条路径仍被允许且 $H(\theta)=a$。在边界 $j+it$ 上，指数因子的模是 $e^{(j-\theta)^2-t^2}$，所以边界函数在各自端点范数下趋于零。结合边界连续性，它在整条实轴上是一致连续的。

设 $k_\varepsilon(t)=(\sqrt{\pi}\varepsilon)^{-1}e^{-t^2/\varepsilon^2}$，取 $\varepsilon>0$，令
$$
H_\varepsilon(z)=\int_{\mathbb R} k_\varepsilon(t)H(z+it)\,dt.
$$
这里先在 $A_\Sigma$ 中取 Bochner 积分。被积函数连续且范数由一个可积函数控制，所以积分存在。由同一统一界和支配收敛，$H_\varepsilon$ 在闭条带上连续且有界。在内部固定一个小圆，虚向平移后仍在内部，故可交换小圆上的 Cauchy 积分与高斯积分。这样得到 $H_\varepsilon$ 的 Cauchy 公式，因而它全纯。在第 $j$ 条边界，高斯积分可直接在 $A_j$ 中计算，同样给出按端点范数连续且有界的函数。通过连续嵌入可将它识别成 $H_\varepsilon$ 的对应边界值。这说明 $H_\varepsilon$ 也是允许的路径。由边界函数的一致连续性，
$$
\sup_{y\in\mathbb R}\|H_\varepsilon(j+iy)-H(j+iy)\|_{A_j}
\le \int k_\varepsilon(t)\sup_y\|H(j+i(y+t))-H(j+iy)\|_{A_j}\,dt
\longrightarrow 0.
\tag{12.4}
$$
在 $|t|$ 小的部分用一致连续性，在其余部分用边界的统一界和趋零的高斯尾质量，即得极限。

关键是 $H_\varepsilon(\theta)$ 同时属于两个端点。对和空间值函数 $z\mapsto e^{(z-\theta)^2/\varepsilon^2}H(z)$，沿窄矩形用 Cauchy 定理，将直线 $\operatorname{Re}z=\theta$ 的竖直积分移到 $\operatorname{Re}z=j$。如果矩形的一边在条带边界，可先稍向内移动后凭连续性取极限。水平两边上的范数界含因子 $e^{-T^2/\varepsilon^2}$，当高度 $T\to\infty$ 时它们的积分消失。于是对 $j=0,1$ 都有
$$
H_\varepsilon(\theta)
=\frac1{\sqrt{\pi}\varepsilon}\int_{\mathbb R}
e^{(j-\theta+it)^2/\varepsilon^2}H(j+it)\,dt.
\tag{12.5}
$$
右侧在 $A_j$ 范数下绝对可积，故这个值属于交空间。由（12.4），$\|H_\varepsilon(\theta)-a\|_\theta\le\|H_\varepsilon-H\|_{\mathcal F}\to0$。当端点不允许有限支撑在全空间稠密时，这个结论仍可限制中间空间的闭包，下一章的双无穷端点会用到它。

## 习题

[查看本章题解](SOLUTIONS.md#第十二章)

<div data-mb-exercise="ch12-ex01">

**练习 12.1。** 若同一个向量空间 $\mathbb C$ 的两端点范数为 $\alpha_0|\cdot|,\alpha_1|\cdot|$，求和空间范数，并解释它一般为什么与中间范数不同。

</div>

<div data-mb-exercise="ch12-ex02">

**练习 12.2。** 若两个端点是同一个 Banach 空间 $A$，带同一个范数与同一个嵌入，证明 $[A,A]_\theta=A$ 等距成立。

</div>

<div data-mb-exercise="ch12-ex03">

**练习 12.3。** 在一维端点权重为 $2,8$、$\theta=1/3$ 时，写出命中 $a$ 且两条边界代价相等的路径；算出其精确插值范数。

</div>

<div data-mb-exercise="ch12-ex04">

**练习 12.4。** 取 $A_0=\mathbb C e_1$、$A_1=\mathbb C e_2$，它们是 $\mathbb C^2$ 中的两个坐标轴，范数取坐标模。用坐标投影与 (12.3) 判断这个中间空间，比较它与和空间。

</div>

<div data-mb-exercise="ch12-ex05">

**练习 12.5。** 对 $a\in A_0\cap A_1$，不引用任何空间识别公式，直接构造 $F$ 证明 $\|a\|_\theta\le\|a\|_{A_0}^{1-\theta}\|a\|_{A_1}^\theta$。零向量怎样处理？

</div>

<div data-mb-exercise="ch12-ex06">

**练习 12.6。** 对定理 12.3 中衰减后的路径 $H$，再假设两边界在各自端点范数下满足同一个全局 Hölder 界 $\|H(j+iy)-H(j+iy')\|_{A_j}\le L|y-y'|^\alpha$，其中 $0<\alpha\le1$。由（12.4）求 $\|H_\varepsilon(\theta)-H(\theta)\|_\theta$ 的误差上界，给出 $\alpha=1$ 时的常数，再由（12.5）分别估计 $\|H_\varepsilon(\theta)\|_{A_j}$。

</div>
