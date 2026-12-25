# 第一百一十章　熵的下确界能否由一个真正的概率密度取得

Perelman 的 $\mu$ 熵单调性此前只需要取下确界，并不要求存在极小密度，因此其不塌缩应用已经成立。但若希望从熵单调式的等号读出几何结构，就必须确知晚端存在一个真正实现下确界的正光滑测试函数。本章先解决变分问题中的紧性与弱 Euler 方程，再补足对数非线性的正则性；严格正性留给下一章专门证明。

## 110.1 固定度量与尺度的优化问题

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
$$
 \|u\|_p^2\le C_S(\|\nabla u\|_2^2+\|u\|_2^2),\qquad
    p=\frac{2n}{n-2}>2 .
$$
经光滑稠密性，它也适用于 $H^1$ 函数；$u^2\log u^2$ 的绝对值由 $C(1+|u|^{q})$ 控制，其中任取 $2<q<p$，因此 (110.1) 在该类有良好意义。

对归一严格正测试函数，(98.2) 前的 Jensen 计算给
$$
 \int u^2\log u^2\,dV
      \le\frac n2\log(C_S(1+E)),\qquad E=\int|\nabla u|^2dV.
$$
设 $R\ge-A$，则
$$
 \mathscr F(u)\ge4\tau E-\tau A-\frac n2\log(C_S(1+E)).
 \tag{110.2}
$$
当 $E\to\infty$，右端趋于正无穷，因为线性项胜过对数；它在 $E\ge0$ 上还有有限下界。这说明从严格正光滑归一函数取极小列时，梯度能量必一致有界，并且下确界有限。常量归一函数提供明确的有限上界。

## 110.2 直接法及对数熵的连续性

选择严格正光滑的归一极小列 $u_j$，使 $\mathscr F(u_j)\to\lambda_\tau$。由 (110.2) 得 $H^1$ 一致有界。我们使用标准紧流形 Rellich 紧嵌入 $H^1(M)\hookrightarrow L^2(M)$，本书第五十四章已把它作为光滑紧边值问题的基础分析输入。于是取子列存在 $u\in H^1$，使得 $u_j\rightharpoonup u$ 于 $H^1$，$u_j\to u$ 于 $L^2$。再取子列可令几乎处处收敛，故 $u\ge0$，并且 $\int u^2=1$。弱下半连续给
$$
 \int|\nabla u|^2dV\le\liminf_j\int|\nabla u_j|^2dV.
$$
曲率项因 $R$ 有界且 $u_j^2\to u^2$ 于 $L^1$ 而收敛。

对数熵也连续，但不能仅凭 $L^2$ 收敛直接断言。由 Sobolev，$u_j$ 的 $L^p$ 范数一致有界；任取 $q\in(2,p)$，对大值 $a\ge B>1$ 有 $a^2|\log a^2|\le C_q a^q\le C_q B^{q-p}a^p$。因此
$$
 \sup_j\int_{\{u_j>B\}}|u_j^2\log u_j^2|\,dV
              \le C B^{q-p}\longrightarrow0 .
$$
极限 $u$ 的相应尾积分也趋零。在截断到 $[0,B]$ 的部分，函数 $z^2\log z^2$ 的连续延拓有界，几乎处处收敛配合支配收敛给截断熵收敛。将截断误差由上述尾界吸收，即
$$
 \int u_j^2\log u_j^2dV\longrightarrow
                         \int u^2\log u^2dV .
 \tag{110.3}
$$
故 $\mathscr F(u)\le\lambda_\tau$。

还必须证明没有把原来只在严格正光滑函数上的下确界悄悄换成更低的值。对任意非负 $H^1$ 归一函数 $u$，用有限个非负单位分解切断后在坐标中非负卷积光滑化，累加得到非负光滑 $u_j'$ 使其在 $H^1$ 中收敛到 $u$。这里使用标准 Euclidean $H^1$ 光滑稠密性，坐标范数的等价和有限单位分解使之适用于紧流形。给每个近似加小正常数再归一化，仍在 $H^1$ 中收敛到 $u$。取子列几乎处处收敛，再用同样的尾界，熵、动能及曲率项全部收敛。于是 $\lambda_\tau\le\mathscr F(u)$。综上，$u$ 实现下确界。

若考虑任意实值而不必非负的归一 $H^1$ 函数 $v$，绝对值的弱链式公式给 $|\nabla|v||\le|\nabla v|$ 几乎处处，其他两项只依赖 $v^2$，故 $\lambda_\tau\le\mathscr F(|v|)\le\mathscr F(v)$。因此刚才获得的 $u$ 也是全体实归一 $H^1$ 函数中的全局极小者；这使我们可以采用普通有符号变分，而不需要在零集上局限成单侧变分。

## 110.3 Euler–Lagrange 方程包括哪个常数

取任意实光滑测试函数 $v$，考虑归一变分
$$
 u_\epsilon=\frac{u+\epsilon v}{\|u+\epsilon v\|_2}.
$$
它在零参数的导数为 $v-u\int uv$。对数能量被积函数 $F(z)=z^2\log z^2$ 在全实轴上 $C^1$，$F'(z)=2z(\log z^2+1)$ 在零点连续延拓为零。由于 $v$ 光滑有界，且 $u\in L^p,p>2$，该导数的增长在一个小变分参数区间内可由 $C(1+|u|^{q})$（$2<q<p$）支配，因此可以对熵积分求一阶导数。得到 $\mathscr F$ 的一阶变分除以二是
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
这里 $u\log u^2$ 在零点连续延拓为零；弱意义由上一行对所有光滑测试 $v$ 的积分关系给出。这个常数来自归一化下极小值本身，而不是预先指定的标量曲率参数。

## 110.4 从弱方程提升到经典二阶解

本节使用标准光滑紧流形上的椭圆正则性：若分布意义下 $\Delta_g u=H$，$u$ 为已有的 $H^1$ 解，且 $H\in L^q$、$1<q<\infty$，则 $u\in W^{2,q}$；配合 Sobolev 嵌入，$q<n/2$ 时 $W^{2,q}\hookrightarrow L^{nq/(n-2q)}$，$q>n/2$ 时嵌入某个 $C^{0,\beta}$（$0<\beta<\min(1,2-n/q)$）。在临界 $q=n/2$ 时可先把 $q$ 略降，再得到任意大的有限 $L^r$ 指数。另使用 Hölder 右端的标准 Schauder 提升 $H\in C^{0,\beta}\Rightarrow u\in C^{2,\beta}$，这些是明确的椭圆分析输入，而非从变分紧性自动获得的正则性。

由 (110.4)，右端具有次幂增长：对任意固定 $\epsilon>0$，存在 $C_\epsilon$ 使
$$
 |\Delta u|\ \text{的分布右端}\ \le C_\epsilon(1+u^{1+\epsilon}).
$$
这里 $R$ 有界、$\lambda_\tau$ 有限、$\tau>0$ 固定；$u\log u^2$ 在小值区有界，在大值区不超过任意给定的 $u^{1+\epsilon}$ 倍常数。取初始指数 $p_0=2n/(n-2)>2$，选 $\epsilon>0$ 足够小，使 $p_0/(1+\epsilon)>1$ 以及 $\epsilon/p_0<1/n$。若已知 $u\in L^{p_j}$，则右端在 $L^{q_j}$，其中 $q_j=p_j/(1+\epsilon)$。在 $q_j<n/2$ 时由上述正则性可提升到 $p_{j+1}$：
$$
 \frac1{p_{j+1}}=\frac{1+\epsilon}{p_j}-\frac2n
                       <\frac1{p_j}-\frac1n .
$$
因为 $p_j$ 递增，这个严格下降至少以同一量级持续。故经过有限步必达到 $q_j\ge n/2$，否则倒数会变成负值。若等于临界值，先降低 $q$ 到略小于 $n/2$ 的值以取得充分大的有限 $p$，再一步达到 $q>n/2$。于是 $u$ 有某个 Hölder 连续代表，并在紧流形上有界。

现在 $u\log u^2$ 在其有界非负值域上关于 $u$ 是任意指数 $0<\gamma<1$ 的 Hölder 函数：在靠近零的区间，由积分其导数 $2+\log u^2$，长度 $d$ 的极端小区间的变化量可用 $C d(1+|\log d|)$ 控制，这又小于某常数乘 $d^\gamma$；远离零则导数有界。因而它与 Hölder 连续的 $u$ 复合仍为某个正指数的 Hölder 函数。由 Schauder 提升，(110.4) 的非负极小者可以选择为 $C^{2,\beta'}$ 的经典解，其中 $\beta'>0$。它并非恒零，因为 $\|u\|_2=1$。

到这里还没有证明它处处正。对数导数在零附近无界，所以不能简单把 (110.4) 当作拥有有界零阶系数的线性椭圆方程并直接使用通常强最大值原理。下一章对此给出独立的正性屏障，一旦 $u>0$，紧性使其有正下界，非线性便光滑，进一步正则性提升将不再遇到零点障碍。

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
