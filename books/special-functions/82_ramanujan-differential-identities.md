# 第八十二章 Ramanujan 微分恒等式与模协变导数

前两章从乘积和格点和分别构造了 $E_2,E_4,E_6$，并建立了 $\Delta=(E_4^3-E_6^2)/1728$。这里要回答一个自然问题：对这些特殊函数求导，是否又能回到由它们构成的代数中？普通导数不保持模变换形式，但引入一个恰当的修正项后，低权模形式的唯一性足以给出闭合的微分方程。

## 82.1 导数的非齐次变换

以下在上半平面上记

$$
D=\frac1{2\pi i}\frac d{d\tau}=q\frac d{dq},\qquad q=e^{2\pi i\tau},\qquad P=E_2,\quad Q=E_4,\quad R=E_6.
$$

第二个等号用于周期全纯函数的 $q$ 展开。设 $\gamma=\begin{pmatrix}a&b\\c&d\end{pmatrix}\in SL_2(\mathbb Z)$，记 $J=c\tau+d$、$r=c/(2\pi i J)$。由第80章的 $D\log\Delta=P$、$\Delta(\gamma\tau)=J^{12}\Delta(\tau)$，作对数导数（此处只需 $\Delta$ 的对数微分，不必选择全局对数），得到

$$
P(\gamma\tau)=J^2(P+12r).
$$

若 $f$ 是权 $k$ 模形式，则 $f(\gamma\tau)=J^k f(\tau)$。注意 $D$ 对复合函数作用时，$(d/d\tau)(\gamma\tau)=J^{-2}$，因此

$$
(Df)(\gamma\tau)=J^{k+2}(Df+kr f).
$$

括号内第二项就是普通导数破坏齐次性的原因。

**命题（模协变导数）。** 定义

$$
\mathcal D_k f=Df-\frac{k}{12}Pf .
$$

它把权 $k$ 模形式送到权 $k+2$ 模形式，并满足

$$
\mathcal D_{k+\ell}(fg)=g\mathcal D_k f+f\mathcal D_\ell g .
$$

**证明。** 两个非齐次变换项 $krf$ 与 $(k/12)12rf$ 相消，得到 $(\mathcal D_k f)(\gamma\tau)=J^{k+2}\mathcal D_k f(\tau)$。函数在 $\mathbb H$ 全纯，且 $D=q\,d/dq$ 不引入 $q=0$ 的负次幂，故无穷端也全纯。对乘积公式直接展开定义即得。

特别地，若 $f=f_0+O(q)$，则 $\mathcal D_k f=-kf_0/12+O(q)$。协变导数也把尖点形式送至尖点形式。它不是普通导数的简单倍数，却是按权重分级的导数。

## 82.2 低权尖点形式的消失

**引理（低权唯一性）。** 对整数 $0<k<12$，权 $k$ 尖点形式必恒为零。因而权4、6、8模形式分别是 $Q,R,Q^2$ 的常数倍。

**证明。** 设 $f$ 为这样的尖点形式。构造

$$
H=\frac{f^{12}}{\Delta^k}.
$$

$\Delta$ 在上半平面无零点，故 $H$ 全纯；两个权重同为 $12k$，故 $H$ 是模不变量。由于 $f=O(q)$、$\Delta=q+O(q^2)$，有 $H=O(q^{12-k})$，在截断基本区域的无穷端一致趋零。第81.3节的最大模论证给出 $H=0$，遂 $f=0$。对权4、6、8，一般形式减去其常数项乘相应的 $Q,R,Q^2$ 后即是尖点形式，因此为零。

权12恰好不同：尖点形式 $\Delta$ 非零。这里的唯一性只在严格小于12的权重下使用，不需要把完整的模形式维数公式作为外部输入。

## 82.3 三个闭合微分方程

**定理（Ramanujan 微分恒等式）。** 在 $\mathbb H$ 上，

$$
DP=\frac{P^2-Q}{12},\qquad DQ=\frac{PQ-R}{3},\qquad DR=\frac{PR-Q^2}{2}.
$$

**证明。** 对 $Q$，$\mathcal D_4Q$ 是权6形式，常数项 $-1/3$。由低权唯一性，$\mathcal D_4 Q=-R/3$，给出第二式。同理 $\mathcal D_6R$ 是常数项 $-1/2$ 的权8形式，故 $\mathcal D_6R=-Q^2/2$。

对非模形式 $P$，直接计算其修正：因为 $DJ=rJ,\ Dr=-r^2$，对 $P(\gamma\tau)=J^2(P+12r)$ 求导得到

$$
(DP)(\gamma\tau)=J^4(DP+2rP+12r^2).
$$

另一方面 $P(\gamma\tau)^2/12=J^4(P^2/12+2rP+12r^2)$，故 $DP-P^2/12$ 是权4模形式。它在 $\mathbb H$ 及 $q=0$ 全纯，常数项为 $-1/12$，故等于 $-Q/12$。三式同时成立。

这说明 $D$ 保持由 $P,Q,R$ 生成的多项式代数：对任何多项式 $F$，链式法则给出

$$
D F(P,Q,R)=\frac{P^2-Q}{12}F_P+\frac{PQ-R}{3}F_Q+\frac{PR-Q^2}{2}F_R.
$$

这里 $F_P,F_Q,F_R$ 是多项式对三个形式变量的偏导数。本结论不要求先证明这三个函数代数无关。

## 82.4 因子和的卷积恒等式

令 $\sigma_s(n)=\sum_{d\mid n}d^s$，使用前两章给出的 Fourier 级数

$$
P=1-24\sum_{n\ge1}\sigma_1(n)q^n,\quad Q=1+240\sum_{n\ge1}\sigma_3(n)q^n,\quad R=1-504\sum_{n\ge1}\sigma_5(n)q^n.
$$

这些级数在 $|q|<1$ 的紧集绝对收敛，系数可通过乘积卷积及逐项导数比较。第一条微分恒等式在 $q^n$ 的系数是

$$
-288n\sigma_1(n)=-48\sigma_1(n)+576\sum_{m=1}^{n-1}\sigma_1(m)\sigma_1(n-m)-240\sigma_3(n).
$$

化简得到精确算术关系

$$
\boxed{\sum_{m=1}^{n-1}\sigma_1(m)\sigma_1(n-m)=
\frac{5\sigma_3(n)+(1-6n)\sigma_1(n)}{12}}\quad(n\ge1).
$$

例如 $n=3$ 时左侧为 $2\sigma_1(1)\sigma_1(2)=6$，右侧为 $(5\cdot28-17\cdot4)/12=6$。当 $n=1$，空和为零，右侧也为零。

另一个一致性核对来自判别式：

$$
D(Q^3-R^2)=3Q^2 DQ-2R DR=P(Q^3-R^2).
$$

这正重新导出 $D\Delta=P\Delta$。模形式变换、微分系统和乘积表达由此互相校验；下一章将微分系统用于模不变量 $j$ 的局部结构与 Schwarzian 方程。

## 习题

<div data-mb-exercise="ch82-ex01">

从模变换律直接推出 $(Df)(\gamma\tau)=J^{k+2}(Df+krf)$，并证明 $\mathcal D_k$ 保持尖点条件。

</div>
<div data-mb-exercise="ch82-ex02">

说明低权消失引理在 $k=12$ 处为何不能继续成立；证明权12尖点形式必是 $\Delta$ 的常数倍。

</div>
<div data-mb-exercise="ch82-ex03">

由 Ramanujan 恒等式推出 $\mathcal D_8(Q^2)=-2QR/3$ 及 $\mathcal D_{12}(\Delta)=0$，并写出 $D^2P$ 的多项式表达。

</div>
<div data-mb-exercise="ch82-ex04">

比较 $3DQ=PQ-R$ 的 $q^n$ 系数，推出 $\sum_{m=1}^{n-1}\sigma_1(m)\sigma_3(n-m)$ 的显式因子和公式，核对 $n=2$。

</div>
<div data-mb-exercise="ch82-ex05">

利用三条微分恒等式和 $P(0)=Q(0)=R(0)=1$（这里零表示 $q=0$），证明第 $n\ge2$ 阶 Fourier 系数由低阶系数唯一确定，并说明为何一阶仍需一个归一化。

</div>

[本章习题解答](SOLUTIONS.md#第八十二章)
