# 第三十六章　函数没有导数，扩散为什么还能给出初值的变化率

一个传感器只在终值超过阈值时记一分。这是个跳跃函数，不能对单条轨迹的分数直接求导；可很多次扩散的平均通过率却随初值平滑变化。办法不是给跳跃函数硬造一个导数，而是把改变起点的路径一点点移回，在最后一刻使用同一个终值，只求概率权重的变化。这一变换还解释了为什么极短时间内，初值移动可能导致很大的通过率变化。

## 36.1 两条曲线从不同的位置开始，在终点相遇

设 $B$ 为 $d$ 维布朗运动，$X_0^x=x$，且
$$
 dX_s^x=b(X_s^x)\,ds+\sigma\,dB_s ,
$$
其中常矩阵 $\sigma$ 可逆，$b\in C^1$ 且 $\|Db(z)\|\le L$ 对所有 $z$ 成立。它是全局 Lipschitz 漂移，对应强解和分布唯一。固定 $t>0$，定义 $P_t f(x)=\mathbb E[f(X_t^x)]$，只要求 $f$ 是有界 Borel 函数。

**定理 36.1（不对终值函数求导）。** 对任意方向 $v\in\mathbb R^d$，有
$$
 \partial_v P_t f(x)
 =\mathbb E\left[f(X_t^x)\int_0^t
      \Big\langle \sigma^{-1}
      [t^{-1}v+(1-s/t)Db(X_s^x)v],\,dB_s\Big\rangle\right].
\tag{36.1}
$$

它尤其给
$$
 |\partial_v P_t f(x)|
 \le \|f\|_\infty\|\sigma^{-1}\|\|v\|
       \left(t^{-1/2}+L\sqrt{t/3}\right).
\tag{36.2}
$$

虽然公式右边出现导数，那是漂移 $b$ 自身的导数，不是观测函数 $f$ 的导数。

**证明：把终值保住。** 令 $\gamma_s=1-s/t$，置
$\widetilde X_s=X_s^x+\epsilon\gamma_s v$。它从 $x+\epsilon v$ 起步，在时刻 $t$ 回到同一终值 $X_t^x$。为了将 $\widetilde X$ 的方程整理成原漂移，令
$$
 u_s^\epsilon
 =\sigma^{-1}\{b(X_s^x)-b(\widetilde X_s)-\epsilon v/t\}.
$$
则 $d\widetilde X_s=b(\widetilde X_s)ds+\sigma(dB_s+u_s^\epsilon ds)$。$u^\epsilon$ 适应且大小有确定上界 $|\epsilon|\|\sigma^{-1}\|(L+1/t)\|v\|$，故有界 Girsanov 给出新概率密度
$$
 Z_\epsilon=\exp\left\{-\int_0^t\langle u_s^\epsilon,dB_s\rangle
                        -\frac12\int_0^t|u_s^\epsilon|^2\,ds\right\}.
$$
在此概率下，$B+\int u^\epsilon ds$ 是布朗运动，$\widetilde X$ 具有原扩散从 $x+\epsilon v$ 开始的分布。于是
$$
 P_t f(x+\epsilon v)=\mathbb E[Z_\epsilon f(X_t^x)].
\tag{36.3}
$$
注意右边的 $f$ 始终取在同一个随机终值上，因而不必让 $f$ 可微。

**证明：只微分权重。** 写 $Q_\epsilon=\log Z_\epsilon$，$\epsilon\to0$ 时，$u_s^\epsilon/\epsilon$ 依 $L^2(ds\,dP)$ 收敛到 $-\sigma^{-1}[\gamma_s Db(X_s^x)v+v/t]$。这由 $b$ 的可微性、固定导数上界及支配收敛得到。用 Itô 等距，$Q_\epsilon/\epsilon$ 在 $L^2$ 收敛到（36.1）的随机积分。还需验证指数化不改一阶项：有界积分核给 $\mathbb E|Q_\epsilon|^4=O(\epsilon^4)$（例如对随机积分用四阶矩不等式）；且用两倍核的随机指数，得到 $\mathbb E e^{2Q_\epsilon}$ 对小 $\epsilon$ 有界。由
$$
 |e^q-1-q|\le \tfrac12 q^2(1+e^q)
$$
及 Cauchy–Schwarz，得 $\mathbb E|Z_\epsilon-1-Q_\epsilon|=O(\epsilon^2)$。有限有界的 $f$ 允许在（36.3）的期望内取该 $L^1$ 极限，得到（36.1）。最后以 Itô 等距和 $L^2[0,t]$ 三角不等式分别控制常量项及 $\gamma_s$ 项；$\|\gamma\|_2=\sqrt{t/3}$，得（36.2）。

## 36.2 指标函数也可以用

当 $d=1,b=0,\sigma=1$，公式退化成
$$
 \partial_x P_t f(x)=\mathbb E[f(x+B_t)B_t/t].
$$
例如 $f(z)=1_{\{z>0\}}$，右边是被截断的高斯一阶矩，值为 $(2\pi t)^{-1/2}e^{-x^2/(2t)}$。这也是直接对通过概率 $\Phi(x/\sqrt t)$ 求导的结果。对一般漂移，（36.1）给一种仍然不需要终值函数导数的表示；它只用了加性可逆噪声，不能原封不动应用到退化扩散。下一章在线性情形另找哪些方向可以由噪声间接到达。

## 习题

[查看本章题解](SOLUTIONS.md#第三十六章)

<div data-mb-exercise="ch36-ex01">

**练习 36.1（带匀速漂移的阈值）。** 在一维令 $b(z)=b_0$ 恒定、$\sigma>0$。对 $f(z)=1_{\{z>0\}}$，用（36.1）求 $\partial_x P_t f(x)$，并用高斯通过率核对。

</div>

<div data-mb-exercise="ch36-ex02">

**练习 36.2（不同的回合路径）。** 让 $\gamma$ 改为任意绝对连续函数，满足 $\gamma_0=1,\gamma_t=0$ 且导数有界。写出新的 $u_s^\epsilon$ 及由它导出的一阶随机积分权重。

</div>

<div data-mb-exercise="ch36-ex03">

**练习 36.3（为什么先选直线）。** 在常漂移情形，利用 Cauchy–Schwarz 证明 $\int_0^t|\gamma_s'|^2ds\ge1/t$，并找出等号的 $\gamma$。解释这对应上一题权重方差的最小值。

</div>

<div data-mb-exercise="ch36-ex04">

**练习 36.4（可以先扣除一个常数）。** 说明（36.1）中的 $f(X_t^x)$ 可替换为 $f(X_t^x)-a$，其中 $a$ 为确定常数；如何利用此点用 $\operatorname{Var}(f(X_t^x))$ 改写（36.2）的一个上界？

</div>

<div data-mb-exercise="ch36-ex05">

**练习 36.5（全空间的连续性）。** 对 $x,y$ 沿连接它们的直线应用（36.2），证明 $P_t f$ 是 Lipschitz 函数并给出常数。该论证需要先假定 $f$ 连续吗？

</div>
