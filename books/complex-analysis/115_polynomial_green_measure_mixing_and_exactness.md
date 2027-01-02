# 第一百一十五章　多项式 Green 平衡测度的混合性与精确性

上一章建立了转移算子在 Julia 集上的逐点收敛性。本章利用平衡测度的不变性，将该收敛结论推广至平方可积空间，进而证明系统在 Green 平衡测度下具有混合性和精确性。后者是指由远期迭代点生成的尾部事件均具有零或一的概率。论证采用 Hilbert 空间正交投影。

## 115.1 Koopman 算子与转移算子的伴随

在概率空间 $(J_p,\mu_p)$ 中记 $\mathcal H=L^2(J_p,\mu_p;\mathbb C)$，内积以第一变量线性。定义 Koopman 算子

$$
Uf=f\circ p.
$$

由 $p_\#\mu_p=\mu_p$ 可知，该算子保持 $L^2$ 范数，故为有界等距算子；一般不满射。例如在 $p(z)=z^d$ 的单位圆及均匀角测度模型中，任何 $Uf$ 都可选取一个在旋转 $z\mapsto e^{2\pi i/d}z$ 下不变的代表元。然而 $z\mapsto z$ 的等价类不具有该性质（该旋转保持测度且 $d\ge2$），故不属于 $U$ 的值域。

对连续函数 $f$，上一章定义的转移算子 $\mathcal L$ 是各原像函数值的计重平均。由 Cauchy–Schwarz 不等式（权重为概率），

$$
|\mathcal L f(z)|^2\le\mathcal L(|f|^2)(z).
$$

对该不等式应用平衡关系积分，得到 $\|\mathcal L f\|_2\le\|f\|_2$。连续函数在紧度量空间上的有限正则 Borel 测度的 $L^2$ 空间中稠密（可由正则性逼近指标函数），因此 $\mathcal L$ 唯一延拓为 $\mathcal H$ 上的压缩算子，仍记为 $\mathcal L$。该延拓按 $L^2$ 等价类定义，无须为任意代表函数在每个原像处规定点值。

对连续函数 $f,g$，由平衡关系及转移算子的乘法恒等式，

$$
\langle Uf,g\rangle=\int(f\circ p)\overline g\,d\mu_p
=\int\mathcal L((f\circ p)\overline g)d\mu_p
=\int f\,\overline{\mathcal Lg}\,d\mu_p
=\langle f,\mathcal Lg\rangle.
$$

由连续函数的稠密性及算子有界性，此式对所有 $L^2$ 函数成立，故 $\mathcal L=U^*$。又 $\mathcal L U=I$ 在连续函数上成立，因而延拓后仍成立（亦可直接由 $U$ 的等距性得到）。

## 115.2 转移算子的强收敛及混合性

对连续函数 $f$，由第114章可知，$\mathcal L^n f(z)\to\int f\,d\mu_p$ 对全部 $z\in J_p$ 成立，且各项均由 $\|f\|_\infty$ 控制。由支配收敛定理，

$$
\|\mathcal L^n f-\textstyle\int f\,d\mu_p\|_2\longrightarrow0.
$$

对于一般 $f\in L^2$，选连续 $h$ 使 $\|f-h\|_2\le\epsilon$。由 $\mathcal L^n$ 压缩、$\mu_p$ 为概率（从而 $|\int(f-h)d\mu_p|\le\|f-h\|_2$），

$$
\|\mathcal L^n f-\textstyle\int f\,d\mu_p\|_2
\le2\epsilon+\|\mathcal L^n h-\textstyle\int h\,d\mu_p\|_2.
$$

先令 $n\to\infty$，再令 $\epsilon\to0$，得到

$$
\boxed{\mathcal L^n f\longrightarrow \textstyle\int f\,d\mu_p\quad\text{于 }L^2\qquad(f\in L^2).}
$$

利用伴随关系，对任意 $f,g\in L^2$，

$$
\begin{aligned}
\langle f,U^ng\rangle&=\langle \mathcal L^nf,g\rangle\\
&\longrightarrow\left(\int f\,d\mu_p\right)\overline{\left(\int g\,d\mu_p\right)}.
\end{aligned}
$$

此处采用内积对第一变量线性的约定，故第二个积分取复共轭。展开内积等式得到

$$
\int f(z)\overline{g(p^{\circ n}(z))}\,d\mu_p(z)\to
\left(\int f\,d\mu_p\right)\overline{\left(\int g\,d\mu_p\right)}.
$$

这即为混合性（至少二阶混合）。特别地，取集合的指标函数可得

$$
\mu_p(A\cap p^{-n}(B))\to\mu_p(A)\mu_p(B).
$$

混合性蕴含遍历性：若 $p^{-1}(A)=A$ 模零集成立，则左侧取 $B=A$ 时恒为 $\mu_p(A)$，极限又必须是 $\mu_p(A)^2$，故其概率只有零、一两种。

## 115.3 原像 σ 代数与 Hilbert 空间正交投影

令 $\mathcal B$ 为 Julia 集 Borel $\sigma$ 代数并补入所有 $\mu_p$ 零集。令 $\mathcal B_n=\sigma(\{p^{-n}(B): B\text{ 为 Borel 集}\}\cup\mathcal N)$，其中 $\mathcal N$ 是环境完成测度空间 $(J_p,\mathcal B,\mu_p)$ 中的所有零测集。也就是说，由第 $n$ 次迭代点的 Borel 信息生成并补入环境中的全部零测集。于是 $\mathcal B_{n+1}\subset\mathcal B_n$，因为第 $n+1$ 次迭代由第 $n$ 次迭代再作一次 $p$ 决定。这里一份 $\mathcal B_n$ 可测函数只 “观察” 第 $n$ 次迭代点，不直接观察初始点。

令 $\mathcal H_n=U^n\mathcal H$；因 $U$ 等距，$\mathcal H_n$ 闭。实际上

$$
\mathcal H_n=L^2(J_p,\mathcal B_n,\mu_p).
$$

一方面，$U^nf=f\circ p^{\circ n}$ 是 $\mathcal B_n$ 可测的（对等价类选取 Borel 代表元）；另一方面，各生成事件 $p^{-n}(B)$ 的指标函数均可表示为 $U^n\mathbf1_B$，其有限线性组合在 $\mathcal B_n$ 的 $L^2$ 空间中稠密（原像族本身是 $\sigma$ 代数，加入零集不影响 $L^2$ 等价类）。由 $\mathcal H_n$ 的闭性即得所述等式。

定义 $Q_n=U^n\mathcal L^n$。由 $\mathcal L=U^*$、$\mathcal L^nU^n=I$，可得 $Q_n^*=Q_n$ 且 $Q_n^2=Q_n$。其值域恰为 $\mathcal H_n$：$Q_n$ 的值属于该子空间，且对 $U^nf$ 的作用为 $U^nf$。因此 $Q_n$ 是到该闭子空间的正交投影，即 $L^2$ 条件期望 $\mathbb E(f\mid\mathcal B_n)$。亦可通过检验它与原函数对全部 $\mathcal B_n$ 可测平方可积测试函数的内积相等，得到这一刻画。

为明确上述稠密性论证中补入零集的作用，设 $\mathcal C_n=\{A\in\mathcal B:\,\exists B\text{ 为 Borel 集},\ \mu_p(A\triangle p^{-n}(B))=0\}$。由原像与可数并、补集的相容性和零测集对可数并的封闭性，$\mathcal C_n$ 是 $\sigma$ 代数，包含全部 Borel 原像事件及环境零测集；反之任一 $A\in\mathcal C_n$ 均与一个原像事件仅差环境零测集，故属于 $\mathcal B_n$。因此两个 $\sigma$ 代数相等，$\mathcal B_n$ 中任一事件的指标等价类确为某个原像指标函数的等价类。

## 115.4 尾部 σ 代数的平凡性与精确性

由 115.2 的强收敛和 $U^n$ 的等距性，它保持常数，因此

$$
\|Q_n f-\textstyle\int f\,d\mu_p\|_2
=\|\mathcal L^nf-\textstyle\int f\,d\mu_p\|_2\to0.
$$

设 $A$ 属于尾部 $\sigma$ 代数 $\mathcal T=\bigcap_{n\ge0}\mathcal B_n$。取 $f=\mathbf1_A$，由于它属于所有 $\mathcal H_n$，$Q_n f=f$ 对每个 $n$ 成立。但由上述极限，$f=\int f\,d\mu_p$ 于 $L^2$，即该指示函数几乎处处等于其概率这个常数。因而 $\mu_p(A)\in\{0,1\}$。

尾部 $\sigma$ 代数在概率意义下平凡，称为保测变换的精确性（exactness）。因此 $p$ 在其 Green 平衡测度下既是遍历和混合的，又是精确的。此处的尾部事件是对任意远期迭代点都可测的事件，不是任意初始点集合的原像交集。

进一步有一个一般事实：递减的闭子空间 $\mathcal H_n$ 的正交投影 $Q_n$ 强收敛到交集上的正交投影。因为 $m\ge n$ 时 $Q_mQ_n=Q_nQ_m=Q_m$，所以

$$
\|Q_n f-Q_m f\|^2=\|Q_n f\|^2-\|Q_m f\|^2.
$$

投影范数单调非增且非负，故右侧趋于零，存在强极限 $q$。由每个固定的 $\mathcal H_n$ 的闭性可知，$q$ 属于这些子空间的交集，且 $f-q$ 与交集内所有向量正交，故 $q$ 为所求正交投影。在当前情形，已证明该极限是到常数子空间的正交投影。因此尾部事件的平凡性可以等价地用 $L^2$ 子空间的交集刻画。

本章所得混合性和精确性均为定性结论，未建立相关函数衰减的统一速率。幂映射的每个非零 Fourier 模式可以经有限次转移算子作用后消失；但一般 Julia 集及任意 $L^2$ 函数的收敛速率仍需另加条件。

## 115.5 习题

<div data-mb-exercise="ch115-ex01">

证明在 Green 平衡概率的 $L^2$ 空间中 Koopman 算子是等距算子、转移算子延拓为压缩算子，且互为伴随（$\mathcal L=U^*$）。

</div>

<div data-mb-exercise="ch115-ex02">

由 Brolin 前像极限和连续函数稠密性证明 $\mathcal L^nf$ 在 $L^2$ 中强收敛于常数积分，并推导混合性及遍历性。

</div>

<div data-mb-exercise="ch115-ex03">

证明 $\mathcal H_n=U^nL^2$ 是由第 $n$ 次迭代点生成的 $L^2$ 子空间，$Q_n=U^n\mathcal L^n$ 为其正交投影。

</div>

<div data-mb-exercise="ch115-ex04">

利用投影强收敛至常数证明尾部 $\sigma$ 代数平凡；再独立证明递减闭子空间上的正交投影强收敛到交集投影的一般事实。

</div>

<div data-mb-exercise="ch115-ex05">

在 $p(z)=z^d$ 的单位圆上计算 $U^n,\mathcal L^n,Q_n$ 对频率函数 $e_k(z)=z^k$ 的作用，并直接利用 Parseval 恒等式证明任意 $L^2$ 函数的转移算子强收敛结论。

</div>

[本章习题解答](SOLUTIONS.md#第一百一十五章)
