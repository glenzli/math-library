# 第一百一十章　Perelman μ 熵极小者的存在性与弱 Euler–Lagrange 方程

此前建立的 Perelman $\mu$ 熵单调性与不塌缩结论只需使用下确界，而不以极小者存在为前提。研究熵单调性的等号情形，则需证明晚端存在达到下确界的严格正光滑测试函数。本章先用变分直接法证明极小者存在，推导弱 Euler–Lagrange 方程，并建立对数非线性方程的二阶正则性；下一章再证明严格正性。

## 110.1 固定尺度的归一变分问题

设 $(M^n,g)$ 为非空紧闭连通光滑黎曼流形，$n\ge3$，固定 $\tau>0$。这里不随 Ricci 流移动度量。沿用 (98.1) 的归一平方函数，定义
$$
 \mathscr F(u)
  =4\tau\int_M|\nabla u|^2dV+\tau\int_M R u^2dV
                                    -\int_M u^2\log u^2dV,
 \quad\int_Mu^2dV=1.
 \tag{110.1}
$$
取 $0\log0=0$。对于严格正光滑 $u$，有对应的
$f=-\log u^2-\frac n2\log(4\pi\tau)$，且
$$
 \mathcal W(g,f,\tau)=\mathscr F(u)-\frac n2\log(4\pi\tau)-n.
$$
所以 $\mu$ 的下确界等价于 $\lambda_\tau=\inf\mathscr F$ 后减去这两个固定常数。为了应用直接法，先允许 $u\in H^1(M)$ 且归一。第98章的有限坐标 Sobolev 拼接给

以下先明确记 $\lambda_\tau=\inf\{\mathscr F(w):w\in C^\infty(M),\ w>0,\ \|w\|_2=1\}$，即仅在原严格正光滑测试类中取下确界。后面再证明放宽到实值归一 $H^1$ 类不会降低这个数值，以避免在直接法中预设所需的等价性。
$$
 \|u\|_p^2\le C_S(\|\nabla u\|_2^2+\|u\|_2^2),\qquad
    p=\frac{2n}{n-2}>2 .
$$
经光滑稠密性，它也适用于 $H^1$ 函数；$u^2\log u^2$ 的绝对值由 $C(1+|u|^{q})$ 控制，其中任取 $2<q<p$，因此 (110.1) 在该类有良好意义。

对归一严格正测试函数，(98.2) 前的 Jensen 计算给

事实上归一条件使 $u^2dV$ 成为概率测度。对 $p>2$，Jensen 不等式给
$$
 \int u^2\log u^2\,dV
 =\frac{2}{p-2}\int\log(u^{p-2})u^2dV
 \le\frac{2}{p-2}\log\int u^p dV
 =\frac{p}{p-2}\log\|u\|_p^2.
$$
代入 Sobolev 指数 $p=2n/(n-2)$ 即有 $p/(p-2)=n/2$。
$$
 \int u^2\log u^2\,dV
      \le\frac n2\log(C_S(1+E)),\qquad E=\int|\nabla u|^2dV.
$$
设 $R\ge-A$，则
$$
 \mathscr F(u)\ge4\tau E-\tau A-\frac n2\log(C_S(1+E)).
 \tag{110.2}
$$
当 $E\to\infty$ 时，右端趋于正无穷，且在 $E\ge0$ 上有有限下界。因此严格正光滑归一测试函数的极小列具有统一梯度能量界，且下确界有限。归一化常函数则给出有限上界。

## 110.2 变分直接法与对数熵连续性

选择严格正光滑的归一极小列 $u_j$，使 $\mathscr F(u_j)\to\lambda_\tau$。由 (110.2) 得 $H^1$ 一致有界。我们使用标准紧流形 Rellich 紧嵌入 $H^1(M)\hookrightarrow L^2(M)$，本书第五十四章已把它作为光滑紧边值问题的基础分析输入。于是取子列存在 $u\in H^1$，使得 $u_j\rightharpoonup u$ 于 $H^1$，$u_j\to u$ 于 $L^2$。再取子列可令几乎处处收敛，故 $u\ge0$，并且 $\int u^2=1$。弱下半连续给
$$
 \int|\nabla u|^2dV\le\liminf_j\int|\nabla u_j|^2dV.
$$
曲率项因 $R$ 有界且 $u_j^2\to u^2$ 于 $L^1$ 而收敛。

这里平方的 $L^1$ 收敛由 $\|u_j^2-u^2\|_1\le\|u_j-u\|_2(\|u_j\|_2+\|u\|_2)$ 得到。

对数熵也连续，但不能仅凭 $L^2$ 收敛直接断言。由 Sobolev，$u_j$ 的 $L^p$ 范数一致有界；任取 $q\in(2,p)$，对大值 $a\ge B>1$ 有 $a^2|\log a^2|\le C_q a^q\le C_q B^{q-p}a^p$。因此
$$
 \sup_j\int_{\{u_j>B\}}|u_j^2\log u_j^2|\,dV
              \le C B^{q-p}\longrightarrow0 .
$$
极限 $u$ 的相应尾积分也趋零。在截断到 $[0,B]$ 的部分，函数 $z^2\log z^2$ 的连续延拓有界，几乎处处收敛配合支配收敛给截断熵收敛。将截断误差由上述尾界吸收，即

若用连续截断 $G_B(z)=G(\min(z,B))$，$G(z)=z^2\log z^2$，还须计入截断后的常数值 $G(B)$ 在集合 $\{u_j>B\}$ 上的积分。它满足 $|G(B)|\operatorname{Vol}\{u_j>B\}\le C_q B^{q-p}\|u_j\|_p^p$，故同样一致趋零。极限的 $L^p$ 由 Fatou 引理得到，亦满足上述两个尾部估计。
$$
 \int u_j^2\log u_j^2dV\longrightarrow
                         \int u^2\log u^2dV .
 \tag{110.3}
$$
故 $\mathscr F(u)\le\lambda_\tau$。

还须证明将变分空间扩张至非负归一函数并不改变原下确界。对任意非负归一 $H^1$ 函数 $u$，选取有限的非负单位分解，在相应坐标中截断并以非负光滑卷积核光滑化，求和得到非负光滑函数 $u_j'$，其在 $H^1$ 中收敛至 $u$。此处使用 Euclidean $H^1$ 光滑稠密性，以及有限坐标域内各范数的等价性。各近似加趋零的正数并归一化后仍在 $H^1$ 中收敛至 $u$。取几乎处处收敛子列，应用同一尾积分估计，得到熵、梯度能量及曲率项的收敛。因此 $\lambda_\tau\le\mathscr F(u)$，从而 $u$ 达到原下确界。

构造光滑近似时，可选每个非负单位分解函数的支集紧含在其坐标图域内，令乘积在坐标域外作零延拓。取足够小的卷积半径仍保持新支集在该图内，因而可光滑延回流形而不引入边界跃变。用有限个这样的近似求和并加常数 $\delta_j>0$（$\delta_j\to0$），归一化分母趋于1，保持所得 $H^1$ 收敛。

对于任意实值归一 $H^1$ 函数 $v$，绝对值的弱链式公式给出 $|\nabla|v||\le|\nabla v|$ 几乎处处，另两积分只依赖 $v^2$，所以 $\lambda_\tau\le\mathscr F(|v|)\le\mathscr F(v)$。因此所得非负极小者 $u$ 同时也是全体实值归一 $H^1$ 函数的全局极小者，可以采用两侧有符号变分。

## 110.3 归一变分与 Euler–Lagrange 方程

取任意实光滑测试函数 $v$，考虑归一变分
$$
 u_\epsilon=\frac{u+\epsilon v}{\|u+\epsilon v\|_2}.
$$
它在零参数的导数为 $v-u\int uv$。对数能量被积函数 $F(z)=z^2\log z^2$ 在全实轴上 $C^1$，$F'(z)=2z(\log z^2+1)$ 在零点连续延拓为零。由于 $v$ 光滑有界，且 $u\in L^p,p>2$，该导数的增长在一个小变分参数区间内可由 $C(1+|u|^{q})$（$2<q<p$）支配，因此可以对熵积分求一阶导数。得到 $\mathscr F$ 的一阶变分除以二是

更具体地，设 $w_\epsilon=(u+\epsilon v)/N(\epsilon)$，$N(\epsilon)=\|u+\epsilon v\|_2$。小参数区间上 $N$ 有正下界且 $N'$ 有界，所以 $|w_\epsilon|+|\partial_\epsilon w_\epsilon|\le C(1+|u|)$。$G'(z)=2z(1+\log z^2)$ 的绝对值在小值处有界，在大值处可由任意超过一次的幂控制。因此 $|G'(w_\epsilon)\partial_\epsilon w_\epsilon|\le C_q(1+|u|^q)$ 对固定 $2<q<p$ 成立，严格保证归一变分对熵积分的求导。
$$
 \mathscr D(v)=4\tau\int\langle\nabla u,\nabla v\rangle
       +\tau\int Ruv-\int u(\log u^2+1)v .
$$
实际归一变分的导数为零，故 $\mathscr D(v)=\mathscr D(u)\int uv$。而 $\mathscr D(u)=\mathscr F(u)-1=\lambda_\tau-1$。整理多出的 $-1$ 常数，得弱方程
$$
 \boxed{
 -4\tau\Delta u+\tau R u-u\log u^2=\lambda_\tau u,\qquad
 \lambda_\tau=\mu(g,\tau)+\frac n2\log(4\pi\tau)+n .
 }
 \tag{110.4}
$$
约定 $u\log u^2$ 在零点连续延拓为零。弱方程的意义由式 (110.4) 左右两端分别乘以任意光滑测试函数 $v$ 后积分，并对二阶项分部积分确定。方程中的标量系数由归一变分及极小值决定。

## 110.4 弱解的椭圆正则性

本节使用标准光滑紧流形上的椭圆正则性：若分布意义下 $\Delta_g u=H$，$u$ 为已有的 $H^1$ 解，且 $H\in L^q$、$1<q<\infty$，则 $u\in W^{2,q}$；配合 Sobolev 嵌入，$q<n/2$ 时 $W^{2,q}\hookrightarrow L^{nq/(n-2q)}$，$q>n/2$ 时嵌入某个 $C^{0,\beta}$（$0<\beta<\min(1,2-n/q)$）。在临界 $q=n/2$ 时可先把 $q$ 略降，再得到任意大的有限 $L^r$ 指数。另使用 Hölder 右端的标准 Schauder 提升 $H\in C^{0,\beta}\Rightarrow u\in C^{2,\beta}$，这些是明确的椭圆分析输入，而非从变分紧性自动获得的正则性。

由 (110.4)，分布方程可写为 $\Delta u=H$，其中 $H=(\tau Ru-u\log u^2-\lambda_\tau u)/(4\tau)$ 具有任意略超线性的增长上界：对任意固定 $\epsilon>0$，存在 $C_\epsilon$ 使
$$
 |H(x)|\le C_\epsilon(1+u(x)^{1+\epsilon})\qquad\text{几乎处处}.
$$
这里 $R$ 有界、$\lambda_\tau$ 有限、$\tau>0$ 固定；$u\log u^2$ 在小值区有界，在大值区不超过任意给定的 $u^{1+\epsilon}$ 倍常数。取初始指数 $p_0=2n/(n-2)>2$，选 $\epsilon>0$ 足够小，使 $p_0/(1+\epsilon)>1$ 以及 $\epsilon/p_0<1/n$。若已知 $u\in L^{p_j}$，则右端在 $L^{q_j}$，其中 $q_j=p_j/(1+\epsilon)$。在 $q_j<n/2$ 时由上述正则性可提升到 $p_{j+1}$：
$$
 \frac1{p_{j+1}}=\frac{1+\epsilon}{p_j}-\frac2n
                       <\frac1{p_j}-\frac1n .
$$
因为 $p_j$ 递增，这个严格下降至少以同一量级持续。故经过有限步必达到 $q_j\ge n/2$，否则倒数会变成负值。若等于临界值，先降低 $q$ 到略小于 $n/2$ 的值以取得充分大的有限 $p$，再一步达到 $q>n/2$。于是 $u$ 有某个 Hölder 连续代表，并在紧流形上有界。

临界时的降指数只需要有限体积：若 $H\in L^{n/2}$，则对任意 $1<q<n/2$ 亦有 $H\in L^q$。令 $q\uparrow n/2$，相应嵌入指数 $nq/(n-2q)$ 趋于无穷。选其中一个足够大的有限指数，即可对固定的 $\epsilon$ 进行下一步。所得连续代表非负，因为原弱解几乎处处非负且非空开集具有正体积。

现在 $u\log u^2$ 在其有界非负值域上关于 $u$ 是任意指数 $0<\gamma<1$ 的 Hölder 函数：在靠近零的区间，由积分其导数 $2+\log u^2$，长度 $d$ 的极端小区间的变化量可用 $C d(1+|\log d|)$ 控制，这又小于某常数乘 $d^\gamma$；远离零则导数有界。因而它与 Hölder 连续的 $u$ 复合仍为某个正指数的 Hölder 函数。由 Schauder 提升，(110.4) 的非负极小者可以选择为 $C^{2,\beta'}$ 的经典解，其中 $\beta'>0$。它并非恒零，因为 $\|u\|_2=1$。

上述步骤尚未证明极小者处处为正。由于对数导数在零附近无界，不能将 (110.4) 直接视为具有有界零阶系数的线性椭圆方程并应用通常的强最大值原理。下一章将建立独立的正性屏障。得到 $u>0$ 后，紧性给出正下界，方程的非线性项在解的值域邻域内光滑，因而可继续进行高阶正则性提升。

## 习题

<div data-mb-exercise="ch110-ex01">

**练习 110.1。** 从 (110.2) 的右端证明：固定 $\tau>0$ 时任意能量一致有上界的归一测试列具有一致 $H^1$ 界。为什么这一证明本身不保证当 $\tau\downarrow0$ 时的同一梯度界？

</div>

<div data-mb-exercise="ch110-ex02">

**练习 110.2。** 设非负归一函数列 $u_j\to u$ 几乎处处且有一致 $L^p$ 界，$p>2$。详细验证用截断函数 $\min(u_j,B)$ 的熵近似得到 (110.3)，包括截断值处可能产生的额外常数项。

</div>

<div data-mb-exercise="ch110-ex03">

**练习 110.3。** 对归一化变分 $u_\epsilon=(u+\epsilon v)/\|u+\epsilon v\|_2$ 逐项计算导数，重新证明 (110.4) 中的乘子等于 $\lambda_\tau$ 而非 $\lambda_\tau-1$。

</div>

<div data-mb-exercise="ch110-ex04">

**练习 110.4。** 取 $n=6$、$p_0=3$、$\epsilon=1/4$，按第 110.4 节的正则性递推求 $q_0,p_1,q_1$，直到达到某个 $q_j\ge n/2$。为何一开始不能仅凭 $H^1$ 就假定极小函数连续？

</div>

<div data-mb-exercise="ch110-ex05">

**练习 110.5。** 证明非线性 $z\mapsto z\log z^2$ 在任意有界非负区间上、以零点取零延拓，是每个 $0<\gamma<1$ 的 Hölder 函数，但在零点不是 Lipschitz 函数。这说明下一章为何还需单独证明正性。

</div>

[查看本章题解](SOLUTIONS.md#第一百一十章)
