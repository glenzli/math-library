# 第三章　双路干涉仪与有限光子数的相位响应

把一个均衡分束变换接在另一个后面，若中间两路径保持同样的相位，第一次分开的振幅可以再次合回输入路径。若只改变其中一条路径的相位，后一次相加就会改变两种输出的概率。这个过程可以直接写成三个矩阵的乘积。

同一个矩阵乘积作用在不同光子数上，会产生不同的计数规律。一个光子的输出概率读取相位的一次谐波，两个光子各从一条路径进入时，重合事件则能读取二次谐波。随机相位的两个分布可能给出相同的一光子条纹，却给出不同的双光子结果。

## 3.1 从三个酉矩阵到一个有效变换

沿用实均衡矩阵 $B=B_{1/2}$。在两次作用 $B$ 之间加入相位变换
$$
D_\varphi=\operatorname{diag}(1,\mathrm e^{\mathrm i\varphi}),
\qquad \varphi\in\mathbb R .
$$
这是抽象双路干涉仪的模型。按第一章的列向量约定，最先应用的 $B$ 写在最右，因而
$$
U_\varphi=BD_\varphi B
=\frac12\begin{pmatrix}
1+\mathrm e^{\mathrm i\varphi}&1-\mathrm e^{\mathrm i\varphi}\\
1-\mathrm e^{\mathrm i\varphi}&1+\mathrm e^{\mathrm i\varphi}
\end{pmatrix}
=\mathrm e^{\mathrm i\varphi/2}
\begin{pmatrix}
\cos(\varphi/2)&-\mathrm i\sin(\varphi/2)\\
-\mathrm i\sin(\varphi/2)&\cos(\varphi/2)
\end{pmatrix}.
$$
由命题 1.1，逐次提升这三个矩阵与直接作用 $\Gamma(U_\varphi)$ 给出同一 Fock 变换。固定 $n$ 的输入上，外面的共同相位只会乘为 $\mathrm e^{\mathrm i n\varphi/2}$，不会影响计数。对输入 $|1,0\rangle$，第一和第二输出的概率分别为
$$
p(\varphi)=\cos^2(\varphi/2),\qquad 1-p(\varphi)=\sin^2(\varphi/2).
$$
在 $\varphi=0$，$B^2=I$ 使整个状态回到原路径。在 $\varphi=\pi$，两路径被交换。

## 3.2 一个输入端口的数态产生二项计数

**命题 3.1（单端口 $n$ 光子的计数律）。** 输入 $|n,0\rangle$，其中 $n\in\mathbb N_0$，输出端第一路恰有 $k$ 光子而第二路有 $n-k$ 的概率为
$$
\mathbb P(N_1=k)=\binom nk p(\varphi)^k(1-p(\varphi))^{n-k},
\qquad k=0,\ldots,n.
$$
当 $n=0$ 时，概率集中在 $(0,0)$。在 $p=0,1$ 的端点，零次幂仍按 $1$ 计算。

**证明。** 令 $\alpha=(U_\varphi)_{11}$、$\beta=(U_\varphi)_{21}$。由创建算子协变性，输出为 $(\alpha a_1^\dagger+\beta a_2^\dagger)^n|0\rangle/\sqrt{n!}$。两创建算子可交换，故可用二项式展开。占据数基的归一化给出
$$
\frac{\binom nk}{\sqrt{n!}}\alpha^k\beta^{n-k}
(a_1^\dagger)^k(a_2^\dagger)^{n-k}|0\rangle
=\sqrt{\binom nk}\,\alpha^k\beta^{n-k}|k,n-k\rangle.
$$
取平方模得所需式，其中 $|\alpha|^2=p(\varphi)$、$|\beta|^2=1-p(\varphi)$。不同 $k$ 属于正交的占据数子空间，概率之和为 $1$。$\square$

例如 $n=2,\varphi=\pi/2$ 时，三个输出概率为 $1/4,1/2,1/4$，对应占据数 $(2,0),(1,1),(0,2)$。若输入改成每路一个、内态相同的 $|1,1\rangle$，则同一有效矩阵在同一相位下的重合概率为零。两种情形都保持总光子数等于二，差异来自输入占据方式。

## 3.3 每路一个光子时的相位加倍

对 $|1,1\rangle$ 输入，第一块 $B$ 给出
$$
\Gamma(B)|1,1\rangle=\frac{|2,0\rangle-|0,2\rangle}{\sqrt2}.
$$
相位作用后，第二项获得 $\mathrm e^{2\mathrm i\varphi}$，因为两个光子同时处在第二路径。最后一块 $B$ 将 $|2,0\rangle$ 和 $|0,2\rangle$ 分别以 $1/\sqrt2$ 和 $-1/\sqrt2$ 的振幅送入 $|1,1\rangle$。这些系数可直接展开 $(a_1^\dagger+a_2^\dagger)^2$ 和 $(a_1^\dagger-a_2^\dagger)^2$ 核对。故最终重合振幅和概率为
$$
A_{11}=\frac{1+\mathrm e^{2\mathrm i\varphi}}2,\qquad
p_{11}=\cos^2\varphi.
$$
也可直接用定理 2.1 的一般酉矩阵重合公式，此时 $T=p(\varphi)$、$R=1-p(\varphi)$、$|\gamma|=1$，得到 $(T-R)^2=\cos^2\varphi$。在 $\varphi=0$ 或 $\pi$，重合概率为一。在 $\varphi=\pi/2$，两项重合振幅相消。

## 3.4 相位混合能保留哪些谐波

设每次作用的相位 $\varphi$ 取自单位圆上的同一个概率测度 $\mu$，并且不随输入态而变。这里是在不同相位条件下的输出概率上作统计平均。令
$$
\chi_j=\int \mathrm e^{\mathrm i j\varphi}\,\mathrm d\mu(\varphi).
$$
一光子在第一路的平均计数概率为 $(1+\operatorname{Re}\chi_1)/2$，而 $|1,1\rangle$ 的平均重合概率为 $(1+\operatorname{Re}\chi_2)/2$，直接将前两节的余弦平方展开并积分即得。

例如分别考察等概率取 $0,\pi$ 的离散相位，与在 $[0,2\pi)$ 上均匀的相位。两组相位都给出 $\chi_1=0$，所以第一路的一光子概率均为 $1/2$。前者有 $\chi_2=1$，双光子重合概率保持为 $1$，后者有 $\chi_2=0$，重合概率变为 $1/2$。第一谐波相同不足以识别第二谐波。这里的相位平均与第二章的内态平均是不同的统计层次，计算时分别由相位分布和输入密度矩阵决定。

## 练习

<div data-mb-exercise="optical-interferometer-one-photon">

**练习 3.1.** 对一光子输入 $|1,0\rangle$，当 $\varphi=\pi/3$ 时求两个输出振幅及其概率。再写出 $\varphi=\pi$ 时的矩阵，核对两个输入基向量的去向。

</div>

<div data-mb-exercise="optical-interferometer-binomial-count">

**练习 3.2.** 对 $|3,0\rangle$ 输入取 $\varphi=\pi/2$。按 $N_1=0,1,2,3$ 的顺序写出各概率，并用该分布求 $\mathbb E[N_1]$ 与 $\operatorname{Var}(N_1)$。

</div>

<div data-mb-exercise="optical-interferometer-partial-overlap">

**练习 3.3.** 两输入路径各有一个光子，它们的纯内态重叠满足 $|\gamma|^2=1/4$。内态在两块分束器和中间相位变换中均保持。用 $U_\varphi$ 与第二章的公式求重合概率，并计算 $\varphi=0,\pi/2$ 两个取值。

</div>

<div data-mb-exercise="optical-two-point-phase-mixture">

**练习 3.4.** 相位等概率取 $+\pi/3$ 和 $-\pi/3$。分别计算单光子第一路计数概率和内态相同的 $|1,1\rangle$ 重合概率。若改成在算子里直接用两个相位的算术平均值，结果是否一致？

</div>

<div data-mb-exercise="optical-number-superposition-nth-harmonic">

**练习 3.5.** 对整数 $n\ge1$，输入归一化叠加 $(|n,0\rangle+|0,n\rangle)/\sqrt2$，先作用 $D_\varphi$，随后只作用一次 $B$。求最终全体光子都在第一输出路径的概率，说明它在哪一个相位谐波上变化。

</div>
